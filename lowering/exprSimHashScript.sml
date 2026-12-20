(*
 * Hashing builtins (#636)
 *
 * keccak256, sha256 and method_id read a bytestring operand through its
 * pointer and hash it into a buffer of their own: SHA3, a STATICCALL to
 * the sha256 precompile, or keccak then a SHR/SHL by 224 for method_id.
 * The code runs, keeps stmt_state_rel H and changes no memory but its own
 * buffers.  A literal method_id signature is folded to a bytes literal.
 *
 * Composing the operand's fragment with that code needs its operand to
 * survive, which exprOperandVar's compile_lower_value_var gives.
 *
 * TOP-LEVEL:
 *   hash_builtin_types — a well-typed keccak256, sha256 or method_id has
 *     one bytes or string argument and the expected result type
 *   compile_expr_method_id_literal, eval_expr_method_id_literal — a
 *     literal signature compiles and evaluates to its 4-byte selector
 *   compile_keccak256_typed_vv_sim, compile_sha256_typed_vv_sim,
 *   compile_method_id_other_typed_vv_sim — expr_vv_sim of the three,
 *     given expr_body_pre and the argument's expr_sim (exprSimBuiltins'
 *     case lemmas)
 *
 * Helpers: byte views of val_in_memory, memory frames, the SHA3 and
 *   STATICCALL steps, and the per-builtin runs.
 *)
Theory exprSimHash
Ancestors
  exprSimHashBoundary
  bytestringHashProps
  exprBopSimProps
  exprSimVVFrame
  exprSimSource
  exprSimProps
  exprSimHypsDefs
  exprSimDefs
  loweringPosts
  exprSimAlloc
  allocLimits vyperStorageTrace
  list rich_list byte words fragExec ASCIInumbers
  venomExecSemantics venomInst venomState emitHelper emitHelperProps
  builtinHashing exprLoweringProps compileEnv loweringStateRelDefs
   exprSimHyps exprSimLiteralBuffer exprSimWordArgs
  vyperTypeSystem valueEncoding valueEncodingDefs valueEncodingProofs extCallOracle
  vyperAST vyperValue exprLowering vyperInterpreter vyperContext
  vyperCallOutcome vyperCallOutcomeProps venomCallOracleDefs
  vyperValueOperation vyperState exprSimWordBuiltins
  vyperTypeInvariants vyperTypeExprResult vyperTypeExprSoundness
  exprOperandVar
  gasOutcome gasSummary gasSummaryCompose gasExemptCert gasContext
  fragGasMode fragGasPath fragGasSeq fragGasSeqAbort

Theorem hash_builtin_types:
  (b = Keccak256 \/ b = Sha256 \/ b = MethodId) /\
  well_typed_builtin_app ty b ts ==>
  ?t. ts = [t] /\ is_bytes_or_string_type t /\
      (if b = MethodId then
         ty = BaseT (BytesT (Dynamic 4)) \/ ty = BaseT (BytesT (Fixed 4))
       else ty = BaseT (BytesT (Fixed 32)))
Proof
  strip_tac >> gvs[well_typed_builtin_app_def] >>
  Cases_on `ts` >> gvs[] >> rename1 `LENGTH rest = 0` >>
  Cases_on `rest` >> gvs[]
QED

Theorem sha256_computed_request:
  rq.cr_kind = MessageCall /\ rq.cr_target = 2w /\ rq.cr_value = 0 ==>
  computed_precompile rq /\
  take_outcome rq os =
    (if ?outcome rest. os = outcome::rest /\ outcome.co_success then
       failed_outcome rq with
         <| co_success := T;
            co_returnData := word_to_bytes (SHA_256_bytes rq.cr_data) T |>
     else failed_outcome rq, DROP 1 os) /\
  record_request rq rqs = rqs ++ [rq]
Proof
  strip_tac >>
  Cases_on `os` >>
  simp[computed_precompile_def, take_outcome_def, record_request_def] >>
  Cases_on `h.co_success` >> simp[]
QED

(* Covers partial words, including the empty byte sequence. *)
Theorem typed_bytes_prefix:
  LENGTH bs <= 32 ==>
  TAKE (LENGTH bs)
    (word_to_bytes_be
      (typed_val_to_w256 (BaseTV (BytesT bd)) (BytesV bs))) = bs
Proof
  strip_tac >> simp[typed_val_to_w256_def] >>
  `LENGTH (PAD_RIGHT (0w:word8) 32 bs) = 32` by
    simp[PAD_RIGHT, LENGTH_GENLIST] >>
  qspec_then `PAD_RIGHT (0w:word8) 32 bs` mp_tac
    TAKE_word_to_bytes_be_word_of_bytes_be >>
  impl_tac >- simp[] >>
  disch_then (mp_tac o Q.AP_TERM `TAKE (LENGTH bs)`) >>
  Cases_on `LENGTH bs < 32` >>
  simp[TAKE_TAKE_MIN, arithmeticTheory.MIN_DEF, PAD_RIGHT, TAKE_APPEND] >>
  `LENGTH bs = 32` by decide_tac >> gvs[]
QED


(* A write contained in one region cannot change any disjoint region. *)
Theorem mstore_region_frame:
  b <= a /\ a + 32 <= b + sz /\ regions_disjoint b sz off len ==>
  mem_bytes_at off len (mstore a w s).vs_memory =
  mem_bytes_at off len s.vs_memory
Proof
  strip_tac >>
  irule valueEncodingPropsTheory.mstore_mem_bytes_at_disjoint >>
  gvs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac
QED


(* An aborting straight-line run of the emitted code is an actual counted
   path to that abort. *)
Theorem hash_abort_path:
  fn_has_code sa sb func /\ sb.cs_current_bb = sa.cs_current_bb /\
  sb.cs_current_insts = sa.cs_current_insts ++ insts /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) insts /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  run_inst_seq insts s = Abort a t ==>
  ?n j. gas_marked_path F ctx func s n (Abort a (t with vs_inst_idx := j))
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
        isPREFIX insts (DROP s.vs_inst_idx bb.bb_instructions)` by
    (gvs[fn_has_code_def, IS_PREFIX_APPEND] >>
     qexists_tac `l` >>
     PURE_REWRITE_TAC[GSYM APPEND_ASSOC, rich_listTheory.DROP_LENGTH_APPEND] >>
     simp[]) >>
  drule_at (Pat `run_inst_seq _ _ = Abort _ _`) run_inst_seq_abort_gas_path >>
  disch_then (qspecl_then [`F`, `ctx`, `func`, `bb`] mp_tac) >> simp[]
QED

Theorem step_SHA3_bytes:
  eval_operand ptr_op s = SOME p /\ eval_operand len s = SOME n /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs ==>
  step_inst_base (mk_inst iid SHA3 [ptr_op; len] [out]) s =
  OK (update_var out (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) s)
Proof
  simp[venomExecSemanticsTheory.step_inst_base_def,
       venomInstTheory.mk_inst_def, mem_bytes_at_def]
QED

Theorem emit_SHA3_bytes_run:
  emit_op SHA3 [ptr_op; len] sa = (op, sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len s = SOME n /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs ==>
  ?out. op = Var out /\
    run_inst_seq (emitted_insts sa sb) s =
      OK (update_var out
        (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) s) /\
    out = STRING #"%" (toString sa.cs_next_var)
Proof
  strip_tac >> drule emitHelperPropsTheory.emitted_insts_emit_op >> strip_tac >>
  drule_all step_SHA3_bytes >> simp[exprLoweringPropsTheory.run_inst_seq_def]
QED

Theorem compile_keccak256_bytes_run:
  compile_keccak256_bytes ptr_op sa = (op, sb) /\
  (!x. ptr_op = Var x ==> not_fresh_at sa x) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w (LENGTH bs) /\
  mem_bytes_at (b + 32) (LENGTH bs) s.vs_memory = bs /\
  b + 32 < dimword (:256) /\ LENGTH bs < dimword (:256) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME
      (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  pure_rewrite_tac[compile_keccak256_bytes_def, GSYM compile_bytestring_hash_def,
    GSYM word_of_bytes_be_def] >>
  MATCH_ACCEPT_TAC compile_bytestring_hash_run_nofresh
QED


Theorem compile_keccak256_bytes_frame:
  compile_keccak256_bytes ptr_op sa = (op, sb) /\
  (!x. ptr_op = Var x ==> not_fresh_at sa x) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w (LENGTH bs) /\
  mem_bytes_at (b + 32) (LENGTH bs) s.vs_memory = bs /\
  b + 32 < dimword (:256) /\ LENGTH bs < dimword (:256) /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME
      (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) /\
    stmt_state_rel H ctx func cenv cx es t /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  strip_tac >> drule_all compile_keccak256_bytes_run >> strip_tac >>
  qexists_tac `t` >> simp[] >> irule hash_readonly_state_rel >>
  goal_assum drule >> simp[]
QED

Theorem hash_mstore_prefix:
  LENGTH bs <= 32 /\ TAKE (LENGTH bs) (word_to_bytes_be w) = bs ==>
  mem_bytes_at a (LENGTH bs) (mstore a w s).vs_memory = bs
Proof
  strip_tac >> irule LIST_EQ >> simp[LENGTH_mem_bytes_at_proof] >>
  rpt strip_tac >>
  qspec_then `a` (qspec_then `w` (qspec_then `s` mp_tac))
    valueEncodingPropsTheory.mem_bytes_at_mstore_same >>
  disch_then (mp_tac o Q.AP_TERM `\xs. EL x xs`) >>
  simp[EL_mem_bytes_at] >>
  qpat_x_assum `TAKE _ _ = _` (mp_tac o Q.AP_TERM `\xs. EL x xs`) >>
  simp[EL_TAKE, word_to_bytes_be_def]
QED

Theorem emit_SHA3_bytes_frame:
  emit_op SHA3 [ptr_op; len] sa = (op, sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len s = SOME n /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME
      (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  strip_tac >> drule_all emit_SHA3_bytes_run >> strip_tac >>
  qexists_tac `update_var out
      (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) s` >>
  simp[eval_operand_def, lookup_var_update_var, update_var_def] >>
  rpt strip_tac >> gvs[not_fresh_at_def, lookup_var_def,
                       finite_mapTheory.FLOOKUP_UPDATE] >> metis_tac[]
QED

(* Allocate and stage one word, protecting every earlier allocation. *)
Theorem hash_alloc_mstore_frame:
  compile_alloc_buffer 32 sa = (buf, sm) /\
  emit_void MSTORE [buf.buf_operand; val_op] sm = ((), sh) /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  eval_operand val_op s = SOME w /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
  ?t addr. run_inst_seq (emitted_insts sa sh) s = OK t /\
    stmt_state_rel H ctx func cenv cx es t /\
    eval_operand buf.buf_operand t = SOME addr /\
    t.vs_memory = (mstore (w2n addr) w s).vs_memory /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid b len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory) /\
    sh.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sh /\
    sh.cs_next_var = sa.cs_next_var + 1 /\
    sh.cs_next_id = sa.cs_next_id + 2 /\
    local_ptrs_reserved cenv sh /\
    (!x. buf.buf_operand = Var x ==> not_fresh_at sh x) /\
    (!n b sz. local_region cenv es.scopes s n b sz ==>
      mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  `32 < dimword (:256)` by simp[dimword_def] >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  rename1 `eval_operand buf.buf_operand allocated = SOME addr` >>
  `allocated.vs_labels = s.vs_labels` by
    (drule_all hash_alloc_buffer_labels >> simp[]) >>
  `eval_operand val_op allocated = SOME w` by
    (Cases_on `val_op` >> gvs[eval_operand_def] >> metis_tac[]) >>
  `run_inst_seq (emitted_insts sm sh) allocated =
     OK (mstore (w2n addr) w allocated)` by
    (irule literal_emit_mstore_run >>
     qexistsl_tac [`buf.buf_operand`, `val_op`] >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es (mstore (w2n addr) w allocated)` by
    (irule literal_mstore_state_rel >> simp[] >>
     qexistsl_tac [`w2n addr`,
       `mk_inst sa.cs_next_id ALLOCA [Lit 32w]
          [STRING #"%" (toString sa.cs_next_var)]`, `32`] >>
     simp[mk_inst_def] >> rpt strip_tac >>
     first_x_assum drule >> simp[regions_disjoint_def]) >>
  suspend "compose"
QED

Resume hash_alloc_mstore_frame[compose]:
  `sm.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sm /\
   sh.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sh /\
   sh.cs_next_var = sa.cs_next_var + 1 /\
   sh.cs_next_id = sa.cs_next_id + 2 /\
   (!x. buf.buf_operand = Var x ==> not_fresh_at sh x)` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     qpat_x_assum `emit_void _ _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def] >> rpt strip_tac >>
     gvs[emitted_insts_def, not_fresh_at_def, toString_inj,
       rich_listTheory.DROP_LENGTH_APPEND, rich_listTheory.DROP_APPEND1,
       rich_listTheory.DROP_APPEND2]) >>
  `local_ptrs_reserved cenv sh` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `run_inst_seq (emitted_insts sa sh) s =
     run_inst_seq (emitted_insts sm sh) allocated` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `sh.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sh` by
    (irule (cj 2 run_inst_seq_chain) >> goal_assum drule >> simp[]) >>
  `eval_operand buf.buf_operand (mstore (w2n addr) w allocated) = SOME addr` by
    gvs[mstore_def, eval_operand_def, lookup_var_def] >>
  `!aid b len. aid < sa.cs_next_id /\
     FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
     mem_bytes_at b len (mstore (w2n addr) w allocated).vs_memory =
     mem_bytes_at b len s.vs_memory` by
    (rpt strip_tac >>
     `mem_bytes_at b len (mstore (w2n addr) w allocated).vs_memory =
      mem_bytes_at b len allocated.vs_memory` by
       (irule mstore_region_frame >> qexistsl_tac [`w2n addr`, `32`] >>
        simp[] >> qpat_x_assum `!aid b len. aid < sa.cs_next_id /\ _ ==> _` irule >>
        qexists_tac `aid` >> simp[]) >> simp[]) >>
  `!n b sz. local_region cenv es.scopes s n b sz ==>
    mem_bytes_at b sz (mstore (w2n addr) w allocated).vs_memory =
    mem_bytes_at b sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `allocated`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `allocated.vs_memory = s.vs_memory`
       (fn th => pure_rewrite_tac[GSYM th]) >>
     irule mstore_region_frame >>
     qexistsl [`w2n addr`, `32`] >> simp[] >>
     qpat_x_assum `!name b len. local_region _ _ allocated _ _ _ ==> _` drule >> simp[]) >>
  `pure_frame cenv func es sa s (mstore (w2n addr) w allocated)` by
    (match_mp_tac pure_frame_fresh_alloca >>
     qexistsl_tac [`sa.cs_next_id`, `[Lit 32w]`,
                   `[STRING #"%" (toString sa.cs_next_var)]`, `w2n addr`, `32`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
     TRY (simp[mstore_def] >> NO_TAC) >>
     rpt strip_tac >>
     qpat_x_assum `allocated.vs_memory = s.vs_memory`
       (fn th => pure_rewrite_tac[GSYM th]) >>
     irule mstore_region_frame >>
     qexistsl [`w2n addr`, `32`] >> simp[] >>
     gvs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  qexistsl_tac [`mstore (w2n addr) w allocated`, `addr`] >>
  simp[] >> gvs[mstore_def, lookup_var_def] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise hash_alloc_mstore_frame

Theorem compile_keccak256_bytesm_frame:
  compile_keccak256_bytesm val_op (LENGTH bs) sa = (op, sb) /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  eval_operand val_op s = SOME w /\
  LENGTH bs <= 32 /\ TAKE (LENGTH bs) (word_to_bytes_be w) = bs /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME
      (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) /\
    stmt_state_rel H ctx func cenv cx es t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid b len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory) /\
    (!n b sz. local_region cenv es.scopes s n b sz ==>
      mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  qpat_x_assum `compile_keccak256_bytesm _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_keccak256_bytesm_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     comp_return_def] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) [] >>
  strip_tac >> gvs[] >>
  rename1 `compile_alloc_buffer 32 sa = (buf,sm)` >>
  rename1 `emit_void MSTORE [buf.buf_operand; val_op] sm = (u,sh)` >>
  Cases_on `u` >>
  drule_all hash_alloc_mstore_frame >> strip_tac >>
  `LENGTH bs < dimword (:256)` by (simp[dimword_def] >> decide_tac) >>
  rename1 `run_inst_seq (emitted_insts sa sh) s = OK staged` >>
  `eval_operand (Lit (n2w (LENGTH bs))) staged = SOME (n2w (LENGTH bs))` by
    simp[eval_operand_def] >>
  `mem_bytes_at (w2n addr) (w2n (n2w (LENGTH bs):bytes32)) staged.vs_memory = bs` by
    (simp[] >> irule hash_mstore_prefix >> simp[]) >>
  drule_all emit_SHA3_bytes_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sh sb) staged = OK final` >>
  `stmt_state_rel H ctx func cenv cx es final` by
    (irule hash_readonly_state_rel >> goal_assum drule >> simp[]) >>
  `final.vs_memory = staged.vs_memory /\ final.vs_allocas = staged.vs_allocas` by
    (qpat_x_assum `final with vs_vars := _ = _`
       (mp_tac o Q.AP_TERM `\z. (z.vs_memory, z.vs_allocas)`) >> simp[]) >>
  `sb.cs_current_insts = sh.cs_current_insts ++ emitted_insts sh sb` by
    (qpat_x_assum `emit_op SHA3 _ _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def,
       fresh_var_def, emit_def] >> strip_tac >>
     gvs[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND]) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sh sb) staged` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x final = lookup_var x s` by
    (rpt strip_tac >>
     `not_fresh_at sh x` by gvs[not_fresh_at_def] >>
     qpat_x_assum `!x. not_fresh_at sh x ==> _` drule >>
     qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  `pure_frame cenv func es sa s final` by
    (`pure_frame cenv func es sa s final <=> pure_frame cenv func es sa s staged` by
       (irule pure_frame_state_cong >> simp[]) >>
     simp[]) >>
  qexists_tac `final` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!aid b len. aid < sa.cs_next_id /\ _ ==> _` drule >> simp[]) >>
  metis_tac[]
QED

(* Observational frames include zero-filled windows beyond allocated memory. *)
Theorem hash_write_memory_disjoint:
  off + len <= dst \/ dst + LENGTH bytes <= off ==>
  mem_bytes_at off len (write_memory_with_expansion dst bytes s).vs_memory =
  mem_bytes_at off len s.vs_memory
Proof
  strip_tac >> irule LIST_EQ >> simp[LENGTH_mem_bytes_at_proof] >>
  rpt strip_tac >> Cases_on `dst + LENGTH bytes > LENGTH s.vs_memory` >>
  simp[write_memory_with_expansion_def, LET_THM, EL_mem_bytes_at,
       EL_APPEND_EQN, LENGTH_TAKE, rich_listTheory.LENGTH_REPLICATE,
       EL_TAKE, EL_DROP, EL_REPLICATE] >>
  rpt IF_CASES_TAC >> gvs[EL_APPEND_EQN, EL_REPLICATE]
QED

Theorem hash_write_memory_read_self:
  mem_bytes_at dst (LENGTH bytes)
    (write_memory_with_expansion dst bytes s).vs_memory = bytes
Proof
  mp_tac venomMemPropsTheory.write_memory_with_expansion_read_self >>
  disch_then (qspecl_then [`dst`, `bytes`, `s`] assume_tac) >>
  `LENGTH (DROP dst (write_memory_with_expansion dst bytes s).vs_memory) >=
   LENGTH bytes` by
    (qpat_x_assum `TAKE _ _ = _` (mp_tac o Q.AP_TERM `LENGTH`) >> simp[LENGTH_TAKE_EQ] >>
     rpt IF_CASES_TAC >> simp[] >> decide_tac) >>
  gvs[mem_bytes_at_def, TAKE_APPEND, arithmeticTheory.MIN_DEF]
QED

Theorem sha256_consume_outcome:
  rq.cr_kind = MessageCall /\ rq.cr_target = 2w /\ rq.cr_value = 0 /\ rq.cr_static /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success ==>
  consume_call_outcome rq ro 32 s =
    (1w, (write_memory_with_expansion ro
       (word_to_bytes (SHA_256_bytes rq.cr_data) T) s) with
       <| vs_returndata := word_to_bytes (SHA_256_bytes rq.cr_data) T;
          vs_outcomes := rest; vs_requests := s.vs_requests ++ [rq] |>)
Proof
  strip_tac >> drule_all sha256_computed_request >> strip_tac >>
  simp[venomCallOracleDefsTheory.consume_call_outcome_eq,
       adopt_outcome_def, adopt_outcome_deletions_def, failed_outcome_def, TAKE_LENGTH_TOO_LONG, LENGTH_word_to_bytes,
       write_memory_with_expansion_def, LET_THM,
       venom_state_component_equality]
QED

Theorem sha256_consume_outcome_fail:
  rq.cr_kind = MessageCall /\ rq.cr_target = 2w /\ rq.cr_value = 0 /\ rq.cr_static /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) ==>
  consume_call_outcome rq ro 32 s =
    (0w, (write_memory_with_expansion ro [] s) with
      <| vs_returndata := []; vs_outcomes := DROP 1 s.vs_outcomes;
         vs_requests := s.vs_requests ++ [rq] |> )
Proof
  strip_tac >> drule_all sha256_computed_request >> strip_tac >>
  simp[venomCallOracleDefsTheory.consume_call_outcome_eq,
       adopt_outcome_def, adopt_outcome_deletions_def, failed_outcome_def, write_memory_with_expansion_def, LET_THM,
       venom_state_component_equality]
QED

Theorem sha256_exec_ext_call:
  read_memory (w2n args_off) (w2n args_size) s = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success ==>
  exec_ext_call (mk_inst iid STATICCALL ops [out]) s gas 2w 0w
    args_off args_size ret_off (32w:bytes32) T =
  OK (update_var out 1w
      ((write_memory_with_expansion (w2n ret_off)
         (word_to_bytes (SHA_256_bytes bs) T) s) with
         <| vs_returndata := word_to_bytes (SHA_256_bytes bs) T;
            vs_outcomes := rest;
            vs_requests := s.vs_requests ++
              [venom_call_request s 2w 0w args_off args_size T
                 with cr_gas := SOME (w2n gas)] |>))
Proof
  strip_tac >>
  `(w2w (2w:bytes32):address) = 2w` by
    simp[w2w_n2w, fcpTheory.index_bit0, fcpTheory.index_bit1,
         fcpTheory.finite_bit0, fcpTheory.finite_bit1,
         fcpTheory.index_one, fcpTheory.finite_one] >>
  `consume_call_outcome
     (venom_call_request s 2w 0w args_off args_size T with cr_gas := SOME (w2n gas))
     (w2n ret_off) 32 s =
   (1w, (write_memory_with_expansion (w2n ret_off)
         (word_to_bytes (SHA_256_bytes bs) T) s) with
         <| vs_returndata := word_to_bytes (SHA_256_bytes bs) T;
            vs_outcomes := rest;
            vs_requests := s.vs_requests ++
              [venom_call_request s 2w 0w args_off args_size T
                 with cr_gas := SOME (w2n gas)] |>)` by
    (qspecl_then [`venom_call_request s 2w 0w args_off args_size T
                    with cr_gas := SOME (w2n gas)`,
                    `w2n ret_off`, `s`] mp_tac
       (Q.GENL [`rq`, `ro`, `s`] sha256_consume_outcome) >>
     simp[venomCallOracleDefsTheory.venom_call_request_def,
          w2w_n2w, Excl "consume_call_outcome_eq"] ) >>
  simp[exec_ext_call_def, mk_inst_def, Excl "consume_call_outcome_eq",
       dimword_def, fcpTheory.index_bit0, fcpTheory.finite_bit0,
       fcpTheory.index_one, fcpTheory.finite_one]
QED

Theorem sha256_exec_ext_call_fail:
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) ==>
  exec_ext_call (mk_inst iid STATICCALL ops [out]) s gas 2w 0w
    args_off args_size ret_off (32w:bytes32) T =
  if s.vs_outcomes = [] then
    Abort ExHalt_abort (halt_state (set_returndata [] s))
  else
  OK (update_var out 0w
    ((write_memory_with_expansion (w2n ret_off) [] s) with
      <| vs_returndata := []; vs_outcomes := DROP 1 s.vs_outcomes;
         vs_requests := s.vs_requests ++
           [venom_call_request s 2w 0w args_off args_size T
              with cr_gas := SOME (w2n gas)] |>))
Proof
  strip_tac >>
  `(w2w (2w:bytes32):address) = 2w` by
    simp[w2w_n2w, fcpTheory.index_bit0, fcpTheory.index_bit1,
         fcpTheory.finite_bit0, fcpTheory.finite_bit1,
         fcpTheory.index_one, fcpTheory.finite_one] >>
  `consume_call_outcome
     (venom_call_request s 2w 0w args_off args_size T with cr_gas := SOME (w2n gas))
     (w2n ret_off) 32 s =
   (0w, (write_memory_with_expansion (w2n ret_off) [] s) with
     <| vs_returndata := []; vs_outcomes := DROP 1 s.vs_outcomes;
        vs_requests := s.vs_requests ++
          [venom_call_request s 2w 0w args_off args_size T
             with cr_gas := SOME (w2n gas)] |>)` by
    (irule sha256_consume_outcome_fail >>
     simp[venomCallOracleDefsTheory.venom_call_request_def, w2w_n2w] >>
     metis_tac[]) >>
  simp[exec_ext_call_def, mk_inst_def, Excl "consume_call_outcome_eq",
       dimword_def, fcpTheory.index_bit0, fcpTheory.finite_bit0,
       fcpTheory.index_one, fcpTheory.finite_one]
QED

Theorem hash_returndata_immutable_alloca_sep[local]:
  immutable_alloca_sep func cenv cx es (s with vs_returndata := data) <=>
  immutable_alloca_sep func cenv cx es s
Proof
  simp[immutable_alloca_sep_def, local_region_def, lookup_var_def]
QED

Theorem hash_returndata_state_rel:
  stmt_state_rel H ctx func cenv cx es (s with vs_returndata := data) <=>
  stmt_state_rel H ctx func cenv cx es s
Proof
  `fmp_room ctx func (s with vs_returndata := data) <=>
   fmp_room ctx func s` by
    (irule fmp_room_fields_cong >> simp[]) >>
  simp[stmt_state_rel_def, state_rel_def, immutable_base_zero_alt,
       hash_returndata_immutable_alloca_sep,
       local_ptrs_rel_def, local_region_def, local_backed_def,
       lookup_var_def, storage_rel_def, transient_rel_def, immutables_rel_def,
       logs_rel_def, call_ctx_rel_def, accounts_rel_def,
       contract_storage_def, contract_transient_def,
       venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.allocas_non_overlapping_def,
       venomMemDefsTheory.alloca_next_valid_def,
       alloca_room_def, pending_alloca_size_def]
QED

Theorem hash_gas_readings_immutable_alloca_sep[local]:
  immutable_alloca_sep func cenv cx es (s with vs_gas_readings := rs) <=>
  immutable_alloca_sep func cenv cx es s
Proof
  simp[immutable_alloca_sep_def, local_region_def, lookup_var_def]
QED

Theorem hash_gas_readings_state_rel:
  stmt_state_rel H ctx func cenv cx es (s with vs_gas_readings := rs) <=>
  stmt_state_rel H ctx func cenv cx es s
Proof
  `fmp_room ctx func (s with vs_gas_readings := rs) <=>
   fmp_room ctx func s` by
    (irule fmp_room_fields_cong >> simp[]) >>
  simp[stmt_state_rel_def, state_rel_def, immutable_base_zero_alt,
       hash_gas_readings_immutable_alloca_sep,
       local_ptrs_rel_def, local_region_def, local_backed_def,
       lookup_var_def, storage_rel_def, transient_rel_def, immutables_rel_def,
       logs_rel_def, call_ctx_rel_def, accounts_rel_def,
       contract_storage_def, contract_transient_def,
       venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.allocas_non_overlapping_def,
       venomMemDefsTheory.alloca_next_valid_def,
       alloca_room_def, pending_alloca_size_def]
QED

(* GAS pops the next reading, or reads 0w once the readings run out. *)
Theorem step_GAS:
  step_inst_base (mk_inst iid GAS [] [out]) s =
  OK (update_var out (HD (s.vs_gas_readings ++ [0w]))
        (s with vs_gas_readings := DROP 1 s.vs_gas_readings))
Proof
  simp[step_inst_base_opcode_eqs, mk_inst_def, exec_gas_def] >>
  Cases_on `s.vs_gas_readings` >> simp[] >>
  gvs[update_var_def, venom_state_component_equality]
QED

Theorem step_STATICCALL_sha256:
  eval_operand gas_op s = SOME gas /\
  eval_operand args_op s = SOME args_off /\
  eval_operand size_op s = SOME args_size /\
  eval_operand ret_op s = SOME ret_off /\
  read_memory (w2n args_off) (w2n args_size) s = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success ==>
  step_inst_base
    (mk_inst iid STATICCALL [gas_op; Lit 2w; args_op; size_op; ret_op; Lit 32w] [out]) s =
  OK (update_var out 1w
      ((write_memory_with_expansion (w2n ret_off)
         (word_to_bytes (SHA_256_bytes bs) T) s) with
         <| vs_returndata := word_to_bytes (SHA_256_bytes bs) T;
            vs_outcomes := rest;
            vs_requests := s.vs_requests ++
              [venom_call_request s 2w 0w args_off args_size T
                 with cr_gas := SOME (w2n gas)] |>))
Proof
  strip_tac >>
  pure_rewrite_tac [Once step_inst_base_def] >>
  simp[mk_inst_def, eval_operand_def] >>
  irule (SRULE [mk_inst_def] sha256_exec_ext_call) >> simp[]
QED

Theorem step_STATICCALL_sha256_fail:
  eval_operand gas_op s = SOME gas /\
  eval_operand args_op s = SOME args_off /\
  eval_operand size_op s = SOME args_size /\
  eval_operand ret_op s = SOME ret_off /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) ==>
  step_inst_base
    (mk_inst iid STATICCALL [gas_op; Lit 2w; args_op; size_op; ret_op; Lit 32w] [out]) s =
  if s.vs_outcomes = [] then
    Abort ExHalt_abort (halt_state (set_returndata [] s))
  else
  OK (update_var out 0w
    ((write_memory_with_expansion (w2n ret_off) [] s) with
      <| vs_returndata := []; vs_outcomes := DROP 1 s.vs_outcomes;
         vs_requests := s.vs_requests ++
           [venom_call_request s 2w 0w args_off args_size T
              with cr_gas := SOME (w2n gas)] |>))
Proof
  strip_tac >> pure_rewrite_tac [Once step_inst_base_def] >>
  simp[mk_inst_def, eval_operand_def] >>
  irule (SRULE [mk_inst_def] sha256_exec_ext_call_fail) >> metis_tac[]
QED

Theorem hash_outcomes_state_rel:
  stmt_state_rel H ctx func cenv cx es s ==>
  stmt_state_rel H ctx func cenv cx
    (es with outcomes := SOME (DROP 1 s.vs_outcomes))
    (s with vs_outcomes := DROP 1 s.vs_outcomes)
Proof
  `fmp_room ctx func (s with vs_outcomes := DROP 1 s.vs_outcomes) <=>
   fmp_room ctx func s` by
    (irule fmp_room_fields_cong >> simp[]) >>
  `!ce. immutable_alloca_sep func ce cx
          (es with outcomes := SOME (DROP 1 s.vs_outcomes))
          (s with vs_outcomes := DROP 1 s.vs_outcomes) <=>
        immutable_alloca_sep func ce cx es s` by
    simp[immutable_alloca_sep_def, local_region_def, lookup_var_def] >>
  simp[stmt_state_rel_def, state_rel_def, immutable_base_zero_alt,
       local_ptrs_rel_def, local_region_def, local_backed_def,
       lookup_var_def, storage_rel_def, transient_rel_def, immutables_rel_def,
       logs_rel_def, accounts_rel_def, contract_storage_def,
       contract_transient_def, venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.allocas_non_overlapping_def,
       venomMemDefsTheory.alloca_next_valid_def, alloca_room_def,
       pending_alloca_size_def] >>
  strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem hash_sha256_take_state_rel:
  stmt_state_rel H ctx func cenv cx es s /\
  s.vs_outcomes = outcome::rest /\
  read_memory (w2n p) (w2n n) s = bs ==>
  stmt_state_rel H ctx func cenv cx
    (SND (take_call_outcome NONE 2w bs NONE es))
    (s with <|vs_outcomes := rest;
      vs_requests := s.vs_requests ++
        [venom_call_request s 2w 0w p n T with cr_gas := SOME gas]|>)
Proof
  strip_tac >>
  `es.outcomes = SOME (outcome::rest)` by fs[stmt_state_rel_def, state_rel_def] >>
  `LENGTH bs = w2n n` by metis_tac[memoryReadPropsTheory.LENGTH_read_memory] >>
  `request_agree H cx.txn.target (call_outcome_request 2w bs NONE es)
     (venom_call_request s 2w 0w p n T with cr_gas := SOME gas)` by
    (fs[stmt_state_rel_def, state_rel_def, accounts_rel_def, request_agree_def,
        call_outcome_request_def, venom_call_request_def, w2w_n2w,
        fcpTheory.index_bit0, fcpTheory.index_bit1,
        fcpTheory.finite_bit0, fcpTheory.finite_bit1,
        fcpTheory.index_one, fcpTheory.finite_one]) >>
  `!observations. stmt_state_rel H ctx func cenv cx
     (es with <|outcomes := SOME rest;
       requests := es.requests ++ [call_outcome_request 2w bs NONE es];
       storage_trace := observations|>)
     (s with <|vs_outcomes := rest;
       vs_requests := s.vs_requests ++
         [venom_call_request s 2w 0w p n T with cr_gas := SOME gas]|>)` by
    (gen_tac >> irule stmt_state_rel_record_request >> simp[]) >>
  simp[take_call_outcome_def, take_request_outcome_def, call_outcome_request_def,
       record_request_def] >> pairarg_tac >>
  qpat_assum `take_outcome _ _ = _`
    (mp_tac o AP_TERM ``SND:call_outcome # call_outcome list -> call_outcome list``) >>
  simp[take_outcome_rest] >> strip_tac >> gvs[call_outcome_request_def]
QED

Theorem hash_mload_write_word:
  mload dst (write_memory_with_expansion dst (word_to_bytes (w:bytes32) T) s) = w
Proof
  qspecl_then [`dst`, `word_to_bytes (w:bytes32) T`, `s`] mp_tac
    (Q.GENL [`dst`, `bytes`, `s`] hash_write_memory_read_self) >>
  simp[LENGTH_word_to_bytes, mload_def, read_memory_def,
       GSYM mem_bytes_at_def, word_of_bytes_word_to_bytes]
QED

(* Shared computed-precompile tail, independent of input representation. *)
Theorem sha256_tail_run:
  eval_operand ptr_op s = SOME p /\
  eval_operand len_op s = SOME n /\
  eval_operand ret_op s = SOME r /\
  (!x. ptr_op = Var x \/ len_op = Var x \/ ret_op = Var x ==> x <> gas_name) /\
  (!x. ret_op = Var x ==> x <> success_var) /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success ==>
  run_inst_seq
    [mk_inst i0 GAS [] [gas_name];
     mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
       [success_var];
     mk_inst i2 ASSERT [Var success_var] [];
     mk_inst i3 MLOAD [ret_op] [out]] s =
  OK (update_var out (SHA_256_bytes bs)
    (update_var success_var 1w
      ((write_memory_with_expansion (w2n r)
          (word_to_bytes (SHA_256_bytes bs) T)
          (update_var gas_name (HD (s.vs_gas_readings ++ [0w]))
             (s with vs_gas_readings := DROP 1 s.vs_gas_readings))) with
        <| vs_returndata := word_to_bytes (SHA_256_bytes bs) T;
           vs_outcomes := rest;
           vs_requests := s.vs_requests ++
             [venom_call_request s 2w 0w p n T with
                cr_gas := SOME (w2n (HD (s.vs_gas_readings ++ [0w])))] |>)))
Proof
  strip_tac >>
  qabbrev_tac `g = HD (s.vs_gas_readings ++ [0w:bytes32])` >>
  qabbrev_tac `s0 = s with vs_gas_readings := DROP 1 s.vs_gas_readings` >>
  `step_inst_base (mk_inst i0 GAS [] [gas_name]) s = OK (update_var gas_name g s0)` by
    simp[Abbr `g`, Abbr `s0`, step_GAS] >>
  `!x. eval_operand x s0 = eval_operand x s` by
    (Cases >> simp[Abbr `s0`, eval_operand_def, lookup_var_def]) >>
  `!y. lookup_var y s0 = lookup_var y s` by simp[Abbr `s0`, lookup_var_def] >>
  `s0.vs_labels = s.vs_labels` by simp[Abbr `s0`] >>
  `mem_bytes_at (w2n p) (w2n n) s0.vs_memory = bs` by simp[Abbr `s0`] >>
  `eval_operand ptr_op (update_var gas_name g s0) = SOME p /\
   eval_operand len_op (update_var gas_name g s0) = SOME n /\
   eval_operand ret_op (update_var gas_name g s0) = SOME r` by
    (rpt conj_tac >> Cases_on `ptr_op` >> Cases_on `len_op` >> Cases_on `ret_op` >>
     gvs[eval_operand_def, lookup_var_update_var]) >>
  simp[Once run_inst_seq_def] >>
  `read_memory (w2n p) (w2n n) (update_var gas_name g s0) = bs` by
    simp[read_memory_def, update_var_def, GSYM mem_bytes_at_def] >>
  `eval_operand (Var gas_name) (update_var gas_name g s0) = SOME g` by
    simp[eval_operand_def, lookup_var_update_var] >>
  `step_inst_base
    (mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
      [success_var]) (update_var gas_name g s0) =
   OK (update_var success_var 1w
     ((write_memory_with_expansion (w2n r) (word_to_bytes (SHA_256_bytes bs) T)
       (update_var gas_name g s0)) with
       <| vs_returndata := word_to_bytes (SHA_256_bytes bs) T;
          vs_outcomes := rest;
          vs_requests := s.vs_requests ++
            [venom_call_request s 2w 0w p n T with cr_gas := SOME (w2n g)] |>))` by
    (mp_tac (Q.INST [`s` |-> `update_var gas_name g s0`,
       `iid` |-> `i1`, `out` |-> `success_var`,
       `gas_op` |-> `Var gas_name`, `args_op` |-> `ptr_op`,
       `size_op` |-> `len_op`, `ret_op` |-> `ret_op`,
       `gas` |-> `g`, `args_off` |-> `p`, `args_size` |-> `n`,
       `ret_off` |-> `r`] step_STATICCALL_sha256) >>
     simp[Abbr `s0`, update_var_def, venom_call_request_def,
          read_memory_def, GSYM mem_bytes_at_def]) >>
  fs[mk_inst_def] >> simp[Once run_inst_seq_def] >>
  simp[Once run_inst_seq_def, Once step_inst_base_def, eval_operand_def,
       lookup_var_update_var] >>
  qmatch_goalsub_abbrev_tac `run_inst_seq _ final` >>
  `eval_operand ret_op final = SOME r` by
    (Cases_on `ret_op` >>
     gvs[Abbr `final`, eval_operand_def, lookup_var_update_var,
         write_memory_with_expansion_def, LET_THM, update_var_def, lookup_var_def,
         finite_mapTheory.FLOOKUP_UPDATE]) >>
  `mload (w2n r) final = SHA_256_bytes bs` by
    (simp[Abbr `final`, mload_def, update_var_def] >>
     mp_tac (Q.SPECL [`w2n (r:bytes32)`, `SHA_256_bytes bs`, `s0`]
       (Q.GENL [`dst`, `w`, `s`] hash_mload_write_word)) >>
     simp[mload_def, write_memory_with_expansion_def, LET_THM]) >>
  simp[run_inst_seq_def, Once step_inst_base_def, exec_read1_def,
       bind_outputs_def, Abbr `final`]
QED

Theorem sha256_tail_fail:
  eval_operand ptr_op s = SOME p /\
  eval_operand len_op s = SOME n /\
  eval_operand ret_op s = SOME r /\
  (!x. ptr_op = Var x \/ len_op = Var x \/ ret_op = Var x ==> x <> gas_name) /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) ==>
  ?t. run_inst_seq
    [mk_inst i0 GAS [] [gas_name];
     mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
       [success_var];
     mk_inst i2 ASSERT [Var success_var] [];
     mk_inst i3 MLOAD [ret_op] [out]] s =
       Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >>
  qabbrev_tac `g = HD (s.vs_gas_readings ++ [0w:bytes32])` >>
  qabbrev_tac `s0 = s with vs_gas_readings := DROP 1 s.vs_gas_readings` >>
  `step_inst_base (mk_inst i0 GAS [] [gas_name]) s = OK (update_var gas_name g s0)` by
    simp[Abbr `g`, Abbr `s0`, step_GAS] >>
  `!x. eval_operand x s0 = eval_operand x s` by
    (Cases >> simp[Abbr `s0`, eval_operand_def, lookup_var_def]) >>
  `!y. lookup_var y s0 = lookup_var y s` by simp[Abbr `s0`, lookup_var_def] >>
  `s0.vs_labels = s.vs_labels` by simp[Abbr `s0`] >>
  `eval_operand ptr_op (update_var gas_name g s0) = SOME p /\
   eval_operand len_op (update_var gas_name g s0) = SOME n /\
   eval_operand ret_op (update_var gas_name g s0) = SOME r` by
    (rpt conj_tac >> Cases_on `ptr_op` >> Cases_on `len_op` >> Cases_on `ret_op` >>
     gvs[eval_operand_def, lookup_var_update_var]) >>
  `step_inst_base
    (mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
      [success_var]) (update_var gas_name g s0) =
    if s.vs_outcomes = [] then
      Abort ExHalt_abort (halt_state (set_returndata [] (update_var gas_name g s0)))
    else OK (update_var success_var 0w
      ((write_memory_with_expansion (w2n r) [] (update_var gas_name g s0)) with
        <|vs_returndata := []; vs_outcomes := DROP 1 s.vs_outcomes;
          vs_requests := s.vs_requests ++
            [venom_call_request s 2w 0w p n T with cr_gas := SOME (w2n g)]|>))` by
    (mp_tac (Q.INST [`s` |-> `update_var gas_name g s0`, `iid` |-> `i1`,
       `gas_op` |-> `Var gas_name`, `args_op` |-> `ptr_op`, `size_op` |-> `len_op`,
       `ret_op` |-> `ret_op`, `gas` |-> `g`, `args_off` |-> `p`, `args_size` |-> `n`,
       `ret_off` |-> `r`, `out` |-> `success_var`] step_STATICCALL_sha256_fail) >>
     simp[eval_operand_def, lookup_var_update_var, Abbr `s0`, update_var_def,
          venom_call_request_def, read_memory_def] >>
     metis_tac[]) >>
  Cases_on `s.vs_outcomes = []`
  >- (fs[] >>
      simp[Once run_inst_seq_def] >> simp[Once run_inst_seq_def] >>
      qexists_tac `halt_state (set_returndata [] (update_var gas_name g s0))` >> simp[]) >>
  simp[] >>
  `?t. step_inst_base
    (mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
      [success_var]) (update_var gas_name g s0) =
    OK (update_var success_var 0w t)` by
    (qexists `(write_memory_with_expansion (w2n r) []
       (update_var gas_name g s0)) with
       <| vs_returndata := [];
          vs_outcomes := DROP 1 (update_var gas_name g s0).vs_outcomes;
          vs_requests := s.vs_requests ++
            [venom_call_request s 2w 0w p n T with cr_gas := SOME (w2n g)] |>` >>
     simp[Abbr `s0`, update_var_def, venom_call_request_def]) >>
  simp[Once run_inst_seq_def] >>
  fs[mk_inst_def] >> simp[Once run_inst_seq_def] >>
  simp[Once run_inst_seq_def, Once step_inst_base_def, eval_operand_def,
       lookup_var_update_var]
QED

Theorem sha256_tail_frame:
  eval_operand ptr_op s = SOME p /\ eval_operand len_op s = SOME n /\
  eval_operand ret_op s = SOME r /\
  (!x. ptr_op = Var x \/ len_op = Var x \/ ret_op = Var x ==> x <> gas_name) /\
  (!x. ret_op = Var x ==> x <> success_var) /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
  (!x. not_fresh_at sa x ==> x <> gas_name /\ x <> success_var /\ x <> out) /\
  (!name b sz. local_region cenv es.scopes s name b sz ==>
     b + sz <= w2n r \/ w2n r + 32 <= b) /\
  (cenv.ce_is_ctor ==> !src name tv v off.
     (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
     FLOOKUP cenv.ce_module_vars (src,name) =
       SOME (ImmutableLoc off) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (tv,v) ==>
     regions_disjoint off (type_memory_size tv) (w2n r) 32) ==>
  ?t. run_inst_seq
    [mk_inst i0 GAS [] [gas_name];
     mk_inst i1 STATICCALL [Var gas_name; Lit 2w; ptr_op; len_op; ret_op; Lit 32w]
       [success_var];
     mk_inst i2 ASSERT [Var success_var] [];
     mk_inst i3 MLOAD [ret_op] [out]] s = OK t /\
    eval_operand (Var out) t = SOME (SHA_256_bytes bs) /\
    stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es)) t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    t.vs_allocas = s.vs_allocas /\
    (!b len. b + len <= w2n r \/ w2n r + 32 <= b ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory)
Proof
  strip_tac >>
  drule_all sha256_tail_run >>
  disch_then (qspecl_then [`out`, `i3`, `i2`, `i1`, `i0`] mp_tac) >>
  qmatch_goalsub_abbrev_tac `run_inst_seq _ s = OK final` >>
  strip_tac >> qexists_tac `final` >> simp[] >>
  `!x. not_fresh_at sa x ==> lookup_var x final = lookup_var x s` by
    (rpt strip_tac >> first_x_assum drule >>
     simp[Abbr `final`, update_var_def, lookup_var_def,
          write_memory_with_expansion_def, LET_THM, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `final.vs_allocas = s.vs_allocas /\
   final.vs_memory = (write_memory_with_expansion (w2n r)
     (word_to_bytes (SHA_256_bytes bs) T) s).vs_memory` by
    simp[Abbr `final`, update_var_def, write_memory_with_expansion_def, LET_THM] >>
  `eval_operand (Var out) final = SOME (SHA_256_bytes bs)` by
    simp[Abbr `final`, eval_operand_def, lookup_var_update_var] >>
  simp[] >> reverse conj_tac
  >- (rpt strip_tac >> irule hash_write_memory_disjoint >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es))
     (s with <|vs_outcomes := rest;
       vs_requests := s.vs_requests ++
         [venom_call_request s 2w 0w p n T with
            cr_gas := SOME (w2n (HD (s.vs_gas_readings ++ [0w])))]|>)` by
    (irule hash_sha256_take_state_rel >> simp[read_memory_def, GSYM mem_bytes_at_def] >>
     metis_tac[]) >>
  `(SND (take_call_outcome NONE 2w bs NONE es)).scopes = es.scopes /\
   (SND (take_call_outcome NONE 2w bs NONE es)).immutables = es.immutables` by
    simp[] >>
  `stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es))
     (final with <| vs_returndata := s.vs_returndata;
                    vs_gas_readings := s.vs_gas_readings |>)` suffices_by
    (simp[hash_returndata_state_rel, hash_gas_readings_state_rel]) >>
  irule literal_state_memory_frame >>
  qexists_tac `s with <|vs_outcomes := rest;
    vs_requests := s.vs_requests ++
      [venom_call_request s 2w 0w p n T with
         cr_gas := SOME (w2n (HD (s.vs_gas_readings ++ [0w])))]|>` >>
  simp[local_region_def, lookup_var_def] >>
  conj_tac
  >- (rpt strip_tac >> irule hash_write_memory_disjoint >> simp[] >>
      qpat_x_assum `!name b sz. local_region _ _ _ _ _ _ ==> _` mp_tac >>
      simp[local_region_def, lookup_var_def] >>
      disch_then (qspecl_then [`name`, `w2n w`, `sz`] mp_tac) >>
      (impl_tac >- metis_tac[]) >> decide_tac) >>
  conj_tac
  >- (rpt strip_tac >> rename1 `PtrVar (Var name_var) sz` >>
      `not_fresh_at sa name_var` by
        (gvs[local_ptrs_reserved_def] >> metis_tac[]) >>
      qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x final = _` drule >>
      simp[lookup_var_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      drule_all local_ptrs_reserved_imm_base >> strip_tac >>
      qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x final = _` drule >>
      simp[lookup_var_def]) >>
  simp[Abbr `final`, update_var_def, LET_THM, venom_call_request_def] >>
  conj_tac
  >- simp[immutableMemoryFrameTheory.immutable_write_memory_capacity, arithmeticTheory.MAX_DEF] >>
  conj_tac
  >- simp[write_memory_with_expansion_def, LET_THM, venom_state_component_equality] >>
  disch_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >> irule hash_write_memory_disjoint >>
  simp[] >> metis_tac[regions_disjoint_def]
QED

Theorem emitted_insts_sha256_tail:
  emit_op GAS [] sa = (gas_op, sg) /\
  emit_op STATICCALL [gas_op; Lit 2w; ptr_op; len_op; ret_op; Lit 32w] sg =
    (success_op, sc) /\
  emit_void ASSERT [success_op] sc = ((), sh) /\
  emit_op MLOAD [ret_op] sh = (op, sb) ==>
  ?gv sv ov.
    gas_op = Var gv /\ success_op = Var sv /\ op = Var ov /\
    gv = STRING #"%" (toString sa.cs_next_var) /\
    sv = STRING #"%" (toString (sa.cs_next_var + 1)) /\
    ov = STRING #"%" (toString (sa.cs_next_var + 2)) /\
    emitted_insts sa sb =
      [mk_inst sa.cs_next_id GAS [] [gv];
       mk_inst (sa.cs_next_id + 1) STATICCALL
         [Var gv; Lit 2w; ptr_op; len_op; ret_op; Lit 32w] [sv];
       mk_inst (sa.cs_next_id + 2) ASSERT [Var sv] [];
       mk_inst (sa.cs_next_id + 3) MLOAD [ret_op] [ov]] /\
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    sb.cs_next_var = sa.cs_next_var + 3
Proof
  simp[emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[emitted_insts_def] >>
  CONV_TAC (DEPTH_CONV (REWR_CONV (GSYM APPEND_ASSOC))) >>
  simp[rich_listTheory.DROP_LENGTH_APPEND]
QED

Theorem emit_sha256_tail_fail:
  emit_op GAS [] sa = (gas_op, sg) /\
  emit_op STATICCALL [gas_op; Lit 2w; ptr_op; len_op; ret_op; Lit 32w] sg =
    (success_op, sc) /\
  emit_void ASSERT [success_op] sc = ((), sh) /\
  emit_op MLOAD [ret_op] sh = (op, sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len_op s = SOME n /\
  eval_operand ret_op s = SOME r /\
  (!x. ptr_op = Var x \/ len_op = Var x \/ ret_op = Var x ==> not_fresh_at sa x) /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s =
    Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >> drule_all emitted_insts_sha256_tail >> strip_tac >> gvs[] >>
  irule sha256_tail_fail >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `!x. _ ==> not_fresh_at sa x`
    (qspec_then `STRING #"%" (toString sa.cs_next_var)` mp_tac) >>
  simp[not_fresh_at_def] >>
  disch_then (qspec_then `sa.cs_next_var` mp_tac) >> simp[]
QED

Theorem emit_sha256_tail_frame:
  emit_op GAS [] sa = (gas_op, sg) /\
  emit_op STATICCALL [gas_op; Lit 2w; ptr_op; len_op; ret_op; Lit 32w] sg =
    (success_op, sc) /\
  emit_void ASSERT [success_op] sc = ((), sh) /\
  emit_op MLOAD [ret_op] sh = (op, sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len_op s = SOME n /\
  eval_operand ret_op s = SOME r /\
  (!x. ptr_op = Var x \/ len_op = Var x \/ ret_op = Var x ==> not_fresh_at sa x) /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
  (!name b sz. local_region cenv es.scopes s name b sz ==>
     b + sz <= w2n r \/ w2n r + 32 <= b) /\
  (cenv.ce_is_ctor ==> !src name tv v off.
     (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
     FLOOKUP cenv.ce_module_vars (src,name) =
       SOME (ImmutableLoc off) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (tv,v) ==>
     regions_disjoint off (type_memory_size tv) (w2n r) 32) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME (SHA_256_bytes bs) /\
    stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es)) t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    t.vs_allocas = s.vs_allocas /\
    (!b len. b + len <= w2n r \/ w2n r + 32 <= b ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory)
Proof
  strip_tac >> drule_all emitted_insts_sha256_tail >> strip_tac >> gvs[] >>
  irule sha256_tail_frame >> simp[] >>
  conj_tac >- metis_tac[] >>
  `!k. sa.cs_next_var <= k ==>
     ptr_op <> Var (STRING #"%" (toString k)) /\
     len_op <> Var (STRING #"%" (toString k)) /\
     ret_op <> Var (STRING #"%" (toString k))` by
    (rpt strip_tac >>
     qpat_x_assum `!x. _ ==> not_fresh_at sa x`
       (qspec_then `STRING #"%" (toString k)` mp_tac) >>
     simp[not_fresh_at_def] >> metis_tac[]) >>
  simp[] >> rpt strip_tac >> gvs[not_fresh_at_def] >> metis_tac[]
QED

Theorem hash_alloc_sha256_tail_fail:
  compile_alloc_buffer 32 sa = (buf,sn) /\
  emit_op GAS [] sn = (gas_op,sg) /\
  emit_op STATICCALL [gas_op; Lit 2w; ptr_op; len_op; buf.buf_operand; Lit 32w]
    sg = (success_op,sc) /\
  emit_void ASSERT [success_op] sc = ((),sh) /\
  emit_op MLOAD [buf.buf_operand] sh = (op,sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len_op s = SOME n /\
  (!x. ptr_op = Var x \/ len_op = Var x ==> not_fresh_at sa x) /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s =
    Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >>
  `32 < dimword (:256)` by simp[dimword_def] >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sn) s = OK allocated` >>
  `allocated.vs_outcomes = s.vs_outcomes` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  `allocated.vs_labels = s.vs_labels` by
    (drule_all hash_alloc_buffer_labels >> simp[]) >>
  `eval_operand ptr_op allocated = SOME p /\
   eval_operand len_op allocated = SOME n` by
    (Cases_on `ptr_op` >> Cases_on `len_op` >>
     gvs[eval_operand_def] >> metis_tac[]) >>
  `sn.cs_next_var = sa.cs_next_var + 1 /\
   sn.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sn` by
    (qpat_x_assum `compile_alloc_buffer 32 sa = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def,
       emit_def] >> strip_tac >> gvs[emitted_insts_def,
       rich_listTheory.DROP_LENGTH_APPEND]) >>
  `!x. ptr_op = Var x \/ len_op = Var x \/ buf.buf_operand = Var x ==>
       not_fresh_at sn x` by
    (rpt strip_tac >> gvs[] >> gvs[not_fresh_at_def] >> metis_tac[]) >>
  `~(?outcome rest. allocated.vs_outcomes = outcome::rest /\ outcome.co_success)` by
    (gvs[stmt_state_rel_def, state_rel_def] >> metis_tac[]) >>
  drule_all emit_sha256_tail_fail >> strip_tac >>
  `sb.cs_current_insts = sn.cs_current_insts ++ emitted_insts sn sb` by
    (drule_all emitted_insts_sha256_tail >> simp[]) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sn sb) allocated` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  metis_tac[]
QED

Theorem hash_alloc_sha256_tail_frame:
  compile_alloc_buffer 32 sa = (buf,sn) /\
  emit_op GAS [] sn = (gas_op,sg) /\
  emit_op STATICCALL [gas_op; Lit 2w; ptr_op; len_op; buf.buf_operand; Lit 32w]
    sg = (success_op,sc) /\
  emit_void ASSERT [success_op] sc = ((),sh) /\
  emit_op MLOAD [buf.buf_operand] sh = (op,sb) /\
  eval_operand ptr_op s = SOME p /\ eval_operand len_op s = SOME n /\
  (!x. ptr_op = Var x \/ len_op = Var x ==> not_fresh_at sa x) /\
  mem_bytes_at (w2n p) (w2n n) s.vs_memory = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME (SHA_256_bytes bs) /\
    stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es)) t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid base len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (base,len) ==>
       mem_bytes_at base len t.vs_memory = mem_bytes_at base len s.vs_memory) /\
    sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
    (!n b sz. local_region cenv es.scopes s n b sz ==>
      mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  `32 < dimword (:256)` by simp[dimword_def] >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sn) s = OK allocated` >>
  `allocated.vs_labels = s.vs_labels` by
    (drule_all hash_alloc_buffer_labels >> simp[]) >>
  `eval_operand ptr_op allocated = SOME p /\
   eval_operand len_op allocated = SOME n` by
    (Cases_on `ptr_op` >> Cases_on `len_op` >>
     gvs[eval_operand_def] >> metis_tac[]) >>
  `sn.cs_next_var = sa.cs_next_var + 1 /\
   sn.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sn` by
    (qpat_x_assum `compile_alloc_buffer 32 sa = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def, fresh_var_def, fresh_id_def,
       emit_def] >> strip_tac >> gvs[emitted_insts_def,
       rich_listTheory.DROP_LENGTH_APPEND]) >>
  `local_ptrs_reserved cenv sn` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `!x. ptr_op = Var x \/ len_op = Var x \/ buf.buf_operand = Var x ==>
       not_fresh_at sn x` by
    (rpt strip_tac >> gvs[] >> gvs[not_fresh_at_def] >> metis_tac[]) >>
  `!name base len. local_region cenv es.scopes allocated name base len ==>
     base + len <= w2n w \/ w2n w + 32 <= base` by
    (rpt strip_tac >> first_x_assum drule >> simp[regions_disjoint_def] >> decide_tac) >>
  `mem_bytes_at (w2n p) (w2n n) allocated.vs_memory = bs` by simp[] >>
  `(cenv.ce_is_ctor ==> !src name tv v off.
     (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
     FLOOKUP cenv.ce_module_vars (src,name) =
       SOME (ImmutableLoc off) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (tv,v) ==>
     regions_disjoint off (type_memory_size tv) (w2n w) 32)` by
    (disch_tac >> rpt gen_tac >>
     disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
     `immutable_alloca_sep func (cenv with ce_module := src) cx es allocated` by
       (fs[stmt_state_rel_def, optionTheory.IS_SOME_EXISTS] >>
        Cases_on `src = cenv.ce_module` >>
        gvs[compileEnvTheory.compile_env_component_equality] >> metis_tac[]) >>
     qpat_x_assum `immutable_alloca_sep _ (_ with ce_module := _) _ _ _` mp_tac >>
     simp[immutable_alloca_sep_def] >> strip_tac >>
     first_x_assum (drule_all_then strip_assume_tac) >>
     qpat_x_assum `!inst b sz. MEM inst _ /\ _ ==> _`
       (qspec_then `mk_inst sa.cs_next_id ALLOCA [Lit 32w]
         [STRING #"%" (toString sa.cs_next_var)]` mp_tac) >>
     simp[mk_inst_def]) >>
  `allocated.vs_outcomes = outcome::rest` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  drule_all emit_sha256_tail_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sn sb) allocated = OK final` >>
  suspend "compose"
QED

Resume hash_alloc_sha256_tail_frame[compose]:
  `sb.cs_current_insts = sn.cs_current_insts ++ emitted_insts sn sb` by
    (drule_all emitted_insts_sha256_tail >> strip_tac >> simp[]) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sn sb) allocated` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb` by
    (irule (cj 2 run_inst_seq_chain) >> goal_assum drule >> simp[]) >>
  `!nm b sz. local_region cenv es.scopes s nm b sz ==>
    mem_bytes_at b sz final.vs_memory = mem_bytes_at b sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `allocated`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!b len. _ \/ _ ==> mem_bytes_at b len final.vs_memory = _`
       (qspecl_then [`b`, `sz`] mp_tac) >>
     impl_tac >- metis_tac[regions_disjoint_def] >> simp[]) >>
  `pure_frame cenv func es sa s final` by
    (match_mp_tac pure_frame_fresh_alloca >>
     qexistsl_tac [`sa.cs_next_id`, `[Lit 32w]`,
                   `[STRING #"%" (toString sa.cs_next_var)]`, `w2n w`, `32`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC) >>
     rpt strip_tac >>
     qpat_x_assum `!b len. _ \/ _ ==> mem_bytes_at b len final.vs_memory = _`
       (qspecl_then [`off`, `len`] mp_tac) >>
     gvs[loweringStateRelDefsTheory.regions_disjoint_def]) >>
  qexists_tac `final` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sn x` by gvs[not_fresh_at_def] >>
      qpat_x_assum `!x. not_fresh_at sn x ==> _` drule >>
      qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >> rename1 `FLOOKUP s.vs_allocas aid = SOME (region_base,len)` >>
  `regions_disjoint (w2n w) 32 region_base len` by
    (qpat_x_assum `!aid b len. aid < sa.cs_next_id /\ _ ==> _` irule >>
     qexists_tac `aid` >> simp[]) >>
  qpat_x_assum `!b len. _ \/ _ ==> mem_bytes_at b len final.vs_memory = _`
    (qspecl_then [`region_base`, `len`] mp_tac) >>
  gvs[regions_disjoint_def] >> decide_tac
QED

Finalise hash_alloc_sha256_tail_frame

(* Length-header/data-pointer prefix shared by memory-backed hashes. *)
Theorem hash_data_prefix_run:
  !address_first.
  (if address_first then
     emit_op ADD [ptr_op; Lit 32w] sa = (data_op, sl) /\
     emit_op MLOAD [ptr_op] sl = (len_op, sm)
   else
     emit_op MLOAD [ptr_op] sa = (len_op, sl) /\
     emit_op ADD [ptr_op; Lit 32w] sl = (data_op, sm)) /\
  (!x. ptr_op = Var x ==> not_fresh_at sa x) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w len /\ b < dimword (:256) ==>
  ?t. run_inst_seq (emitted_insts sa sm) s = OK t /\
    eval_operand len_op t = SOME (n2w len) /\
    eval_operand data_op t = SOME (n2w (b + 32)) /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!x. len_op = Var x \/ data_op = Var x ==> not_fresh_at sm x) /\
    sm.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sm /\
    sm.cs_next_var = sa.cs_next_var + 2 /\ sm.cs_next_id = sa.cs_next_id + 2
Proof
  gen_tac >> Cases_on `address_first` >> simp[]
  >- (simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def,
           fresh_var_def, emit_def] >> strip_tac >> gvs[] >>
      qabbrev_tac `p = STRING #"%"
        (toString sa.cs_next_var)` >>
      qabbrev_tac `l = STRING #"%"
        (toString (sa.cs_next_var + 1))` >>
      qabbrev_tac `u = update_var p (n2w b + 32w) s` >>
      `eval_operand ptr_op u = SOME (n2w b)` by
        (Cases_on `ptr_op` >> gvs[Abbr `p`, Abbr `u`, eval_operand_def,
                                lookup_var_update_var, not_fresh_at_def]) >>
      `step_inst_base (mk_inst sa.cs_next_id ADD [ptr_op; Lit 32w] [p]) s =
       OK u` by
        (simp[Abbr `u`] >> irule emitHelperPropsTheory.step_ADD >> simp[eval_operand_def]) >>
      `mload b u = n2w len` by
        gvs[Abbr `u`, mload_def, update_var_def, mem_word_at_def] >>
      `step_inst_base (mk_inst (sa.cs_next_id + 1) MLOAD [ptr_op] [l]) u =
       OK (update_var l (n2w len) u)` by
        (qpat_assum `eval_operand ptr_op u = _`
           (mp_then Any mp_tac emitHelperPropsTheory.step_MLOAD) >>
         disch_then (qspecl_then [`sa.cs_next_id + 1`, `l`] mp_tac) >>
         simp[w2n_n2w, arithmeticTheory.MOD_LESS]) >>
      simp[emitted_insts_def] >>
      CONV_TAC (DEPTH_CONV (REWR_CONV (GSYM APPEND_ASSOC))) >>
      simp[rich_listTheory.DROP_LENGTH_APPEND, run_inst_seq_def] >>
      unabbrev_all_tac >>
      simp[run_inst_seq_def, eval_operand_def, lookup_var_update_var,
           word_add_n2w, toString_inj, update_var_def,
           lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE, not_fresh_at_def] >>
      rpt strip_tac >> gvs[toString_inj] >>
      first_assum (qspec_then `sa.cs_next_var` assume_tac) >>
      first_assum (qspec_then `sa.cs_next_var + 1` assume_tac) >> gvs[]) >>
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def,
       fresh_var_def, emit_def] >> strip_tac >> gvs[] >>
  `eval_operand ptr_op
     (update_var (STRING #"%" (toString sa.cs_next_var)) (mload b s) s) =
   SOME (n2w b)` by
    (Cases_on `ptr_op` >> gvs[eval_operand_def, lookup_var_update_var,
                            not_fresh_at_def]) >>
  `mload b s = n2w len` by gvs[mload_def, mem_word_at_def] >>
  simp[emitted_insts_def] >>
  CONV_TAC (DEPTH_CONV (REWR_CONV (GSYM APPEND_ASSOC))) >>
  simp[rich_listTheory.DROP_LENGTH_APPEND, Once run_inst_seq_def] >>
  simp[Once step_inst_base_def, mk_inst_def, exec_read1_def] >>
  simp[Once run_inst_seq_def, Once step_inst_base_def, mk_inst_def,
       exec_pure2_def, eval_operand_def, bind_outputs_def] >>
  fs[update_var_def] >>
  simp[run_inst_seq_def, eval_operand_def, lookup_var_update_var,
       word_add_n2w, toString_inj, update_var_def,
       lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE, not_fresh_at_def] >>
  rpt strip_tac >> gvs[toString_inj] >>
  first_assum (qspec_then `sa.cs_next_var` assume_tac) >>
  first_assum (qspec_then `sa.cs_next_var + 1` assume_tac) >> gvs[]
QED

Theorem compile_sha256_bytes_fail:
  compile_sha256_bytes ptr_op sa = (op, sb) /\
  (!x. ptr_op = Var x ==> not_fresh_at sa x) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w len /\ b < dimword (:256) /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 2))]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s =
    Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >>
  qpat_x_assum `compile_sha256_bytes _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_sha256_bytes_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     comp_return_def] >>
  ntac 6 (pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) []) >>
  strip_tac >> gvs[] >>
  rename1 `emit_op ADD [ptr_op; Lit 32w] sa = (data_op, sl)` >>
  rename1 `emit_op MLOAD [ptr_op] sl = (length_op, sm)` >>
  rename1 `compile_alloc_buffer 32 sm = (buf, sn)` >>
  rename1 `emit_op GAS [] sn = (gas_op, sg)` >>
  rename1 `emit_op STATICCALL _ sg = (success_op, sc)` >>
  rename1 `emit_void ASSERT [success_op] sc = (u, sh)` >> Cases_on `u` >>
  drule_all (SIMP_RULE bool_ss [] (Q.SPEC `T` hash_data_prefix_run)) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sm) s = OK prefix` >>
  `prefix.vs_outcomes = s.vs_outcomes` by
    (qpat_x_assum `prefix with vs_vars := _ = _`
       (mp_tac o Q.AP_TERM `\z. z.vs_outcomes`) >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es prefix` by
    (irule hash_readonly_state_rel >> goal_assum drule >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `MEM (mk_inst sm.cs_next_id ALLOCA [Lit 32w]
     [STRING #"%" (toString sm.cs_next_var)]) (fn_insts func)` by simp[] >>
  `!x. data_op = Var x \/ length_op = Var x ==> not_fresh_at sm x` by
    metis_tac[] >>
  `~(?outcome rest. prefix.vs_outcomes = outcome::rest /\ outcome.co_success)` by
    (gvs[stmt_state_rel_def, state_rel_def] >> metis_tac[]) >>
  drule_all hash_alloc_sha256_tail_fail >> strip_tac >>
  `sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb` by
    (qpat_x_assum `compile_alloc_buffer 32 sm = _` mp_tac >>
     qpat_x_assum `emit_op GAS [] sn = _` mp_tac >>
     qpat_x_assum `emit_op STATICCALL _ sg = _` mp_tac >>
     qpat_x_assum `emit_void ASSERT _ sc = _` mp_tac >>
     qpat_x_assum `emit_op MLOAD _ sh = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_var_def,
          fresh_id_def, emit_def] >> rpt strip_tac >>
     gvs[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND, APPEND_ASSOC]) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sm sb) prefix` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  metis_tac[]
QED

Theorem compile_sha256_bytes_frame:
  compile_sha256_bytes ptr_op sa = (op, sb) /\
  (!x. ptr_op = Var x ==> not_fresh_at sa x) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w (LENGTH bs) /\
  mem_bytes_at (b + 32) (LENGTH bs) s.vs_memory = bs /\
  b + 32 < dimword (:256) /\ LENGTH bs < dimword (:256) /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 2))]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME (SHA_256_bytes bs) /\
    stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es)) t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid base len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (base,len) ==>
       mem_bytes_at base len t.vs_memory = mem_bytes_at base len s.vs_memory) /\
    (!nm base sz. local_region cenv es.scopes s nm base sz ==>
      mem_bytes_at base sz t.vs_memory = mem_bytes_at base sz s.vs_memory) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  qpat_x_assum `compile_sha256_bytes _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_sha256_bytes_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     comp_return_def] >>
  ntac 6 (pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) []) >>
  strip_tac >> gvs[] >>
  rename1 `emit_op ADD [ptr_op; Lit 32w] sa = (data_op, sl)` >>
  rename1 `emit_op MLOAD [ptr_op] sl = (length_op, sm)` >>
  rename1 `compile_alloc_buffer 32 sm = (buf, sn)` >>
  rename1 `emit_op GAS [] sn = (gas_op, sg)` >>
  rename1 `emit_op STATICCALL _ sg = (success_op, sc)` >>
  rename1 `emit_void ASSERT [success_op] sc = (u, sh)` >> Cases_on `u` >>
  `b < dimword (:256)` by
    gvs[dimword_def, fcpTheory.index_bit0, fcpTheory.finite_bit0,
        fcpTheory.index_one, fcpTheory.finite_one] >>
  drule_all (SIMP_RULE bool_ss [] (Q.SPEC `T` hash_data_prefix_run)) >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sm) s = OK prefix` >>
  `stmt_state_rel H ctx func cenv cx es prefix` by
    (irule hash_readonly_state_rel >> goal_assum drule >> simp[]) >>
  `local_ptrs_reserved cenv sm` by
    (irule local_ptrs_reserved_next_var >> qexists_tac `sa` >> simp[]) >>
  `MEM (mk_inst sm.cs_next_id ALLOCA [Lit 32w]
     [STRING #"%" (toString sm.cs_next_var)]) (fn_insts func)` by simp[] >>
  `prefix.vs_memory = s.vs_memory /\ prefix.vs_allocas = s.vs_allocas` by
    (qpat_x_assum `prefix with vs_vars := _ = _`
       (mp_tac o Q.AP_TERM `\z. (z.vs_memory,z.vs_allocas)`) >> simp[]) >>
  `mem_bytes_at (w2n (n2w (b + 32):bytes32))
     (w2n (n2w (LENGTH bs):bytes32)) prefix.vs_memory = bs` by simp[] >>
  `!x. data_op = Var x \/ length_op = Var x ==> not_fresh_at sm x` by
    metis_tac[] >>
  `prefix.vs_outcomes = outcome::rest` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  drule_all hash_alloc_sha256_tail_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sm sb) prefix = OK final` >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sm sb) prefix` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `!nm lb sz. local_region cenv es.scopes s nm lb sz ==>
    mem_bytes_at lb sz final.vs_memory = mem_bytes_at lb sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `prefix`] >> gvs[] >> metis_tac[]) >>
  `pure_frame cenv func es sa s final` by
    (match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es`, `sm`, `prefix`] >> simp[] >>
     rpt strip_tac >> qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >>
     simp[]) >>
  qexists_tac `final` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sm x` by gvs[not_fresh_at_def] >>
      qpat_x_assum `!x. not_fresh_at sm x ==> _` drule >>
      qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >> rename1 `FLOOKUP s.vs_allocas aid = SOME (region_base,len)` >>
  qpat_x_assum `!aid base len. aid < sm.cs_next_id /\ _ ==> _`
    (qspecl_then [`aid`, `region_base`, `len`] mp_tac) >> simp[]
QED

Theorem compile_sha256_bytesm_fail:
  compile_sha256_bytesm val_op len sa = (op, sb) /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  eval_operand val_op s = SOME w /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 1))]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s =
    Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >>
  qpat_x_assum `compile_sha256_bytesm _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_sha256_bytesm_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     comp_return_def] >>
  ntac 6 (pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) []) >>
  strip_tac >> gvs[] >>
  rename1 `compile_alloc_buffer 32 sa = (in_buf,sm)` >>
  rename1 `emit_void MSTORE [in_buf.buf_operand; val_op] sm = (u,sd)` >>
  rename1 `compile_alloc_buffer 32 sd = (out_buf,sn)` >>
  rename1 `emit_op GAS [] sn = (gas_op,sg)` >>
  rename1 `emit_op STATICCALL _ sg = (success_op,sc)` >>
  rename1 `emit_void ASSERT [success_op] sc = (v,sh)` >> Cases_on `v` >>
  drule_all hash_alloc_mstore_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sd) s = OK staged` >>
  `staged.vs_outcomes = s.vs_outcomes` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  `eval_operand (Lit (n2w len)) staged = SOME (n2w len)` by
    simp[eval_operand_def] >>
  `!x. in_buf.buf_operand = Var x \/ Lit (n2w len) = Var x ==>
       not_fresh_at sd x` by simp[] >>
  `MEM (mk_inst sd.cs_next_id ALLOCA [Lit 32w]
     [STRING #"%" (toString sd.cs_next_var)]) (fn_insts func)` by simp[] >>
  `~(?outcome rest. staged.vs_outcomes = outcome::rest /\ outcome.co_success)` by
    (gvs[stmt_state_rel_def, state_rel_def] >> metis_tac[]) >>
  drule_all hash_alloc_sha256_tail_fail >> strip_tac >>
  `sb.cs_current_insts = sd.cs_current_insts ++ emitted_insts sd sb` by
    (qpat_x_assum `compile_alloc_buffer 32 sd = _` mp_tac >>
     qpat_x_assum `emit_op GAS [] sn = _` mp_tac >>
     qpat_x_assum `emit_op STATICCALL _ sg = _` mp_tac >>
     qpat_x_assum `emit_void ASSERT _ sc = _` mp_tac >>
     qpat_x_assum `emit_op MLOAD _ sh = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_var_def,
          fresh_id_def, emit_def] >> rpt strip_tac >>
     gvs[emitted_insts_def, rich_listTheory.DROP_LENGTH_APPEND, APPEND_ASSOC]) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sd sb) staged` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  metis_tac[]
QED

Theorem compile_sha256_bytesm_frame:
  compile_sha256_bytesm val_op (LENGTH bs) sa = (op, sb) /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  eval_operand val_op s = SOME w /\
  LENGTH bs <= 32 /\ TAKE (LENGTH bs) (word_to_bytes_be w) = bs /\
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 1))]) (fn_insts func) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand op t = SOME (SHA_256_bytes bs) /\
    stmt_state_rel H ctx func cenv cx (SND (take_call_outcome NONE 2w bs NONE es)) t /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid b len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (b,len) ==>
       mem_bytes_at b len t.vs_memory = mem_bytes_at b len s.vs_memory) /\
    (!nm lb sz. local_region cenv es.scopes s nm lb sz ==>
      mem_bytes_at lb sz t.vs_memory = mem_bytes_at lb sz s.vs_memory) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  qpat_x_assum `compile_sha256_bytesm _ _ _ = _` mp_tac >>
  simp_tac (bool_ss ++ pairSimps.PAIR_ss)
    [compile_sha256_bytesm_def, LET_THM, comp_bind_def, comp_ignore_bind_def,
     comp_return_def] >>
  ntac 6 (pairarg_tac >> asm_simp_tac (bool_ss ++ pairSimps.PAIR_ss) []) >>
  strip_tac >> gvs[] >>
  rename1 `compile_alloc_buffer 32 sa = (in_buf,sm)` >>
  rename1 `emit_void MSTORE [in_buf.buf_operand; val_op] sm = (u,sd)` >>
  rename1 `compile_alloc_buffer 32 sd = (out_buf,sn)` >>
  rename1 `emit_op GAS [] sn = (gas_op,sg)` >>
  rename1 `emit_op STATICCALL _ sg = (success_op,sc)` >>
  rename1 `emit_void ASSERT [success_op] sc = (v,sh)` >>
  Cases_on `v` >>
  drule_all hash_alloc_mstore_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sd) s = OK staged` >>
  `LENGTH bs < dimword (:256)` by (simp[dimword_def] >> decide_tac) >>
  `eval_operand (Lit (n2w (LENGTH bs))) staged = SOME (n2w (LENGTH bs))` by
    simp[eval_operand_def] >>
  `mem_bytes_at (w2n addr) (w2n (n2w (LENGTH bs):bytes32)) staged.vs_memory = bs` by
    (simp[] >> irule hash_mstore_prefix >> simp[]) >>
  `!x. in_buf.buf_operand = Var x \/ Lit (n2w (LENGTH bs)) = Var x ==>
       not_fresh_at sd x` by simp[] >>
  `MEM (mk_inst sd.cs_next_id ALLOCA [Lit 32w]
     [STRING #"%" (toString sd.cs_next_var)]) (fn_insts func)` by simp[] >>
  `staged.vs_outcomes = outcome::rest` by
    gvs[stmt_state_rel_def, state_rel_def] >>
  drule_all hash_alloc_sha256_tail_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sd sb) staged = OK final` >>
  suspend "compose"
QED

Resume compile_sha256_bytesm_frame[compose]:
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sd sb) staged` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `!x. not_fresh_at sa x ==> lookup_var x final = lookup_var x s` by
    (rpt strip_tac >>
     `not_fresh_at sd x` by gvs[not_fresh_at_def] >>
     qpat_x_assum `!x. not_fresh_at sd x ==> _` drule >>
     qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  `!nm lb sz. local_region cenv es.scopes s nm lb sz ==>
    mem_bytes_at lb sz final.vs_memory = mem_bytes_at lb sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `staged`] >> simp[] >> metis_tac[]) >>
  `pure_frame cenv func es sa s final` by
    (match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es`, `sd`, `staged`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x staged = _` drule >>
     simp[]) >>
  qexists_tac `final` >> simp[] >> reverse conj_tac
  >- metis_tac[] >> rpt strip_tac >>
  `FLOOKUP staged.vs_allocas aid = SOME (b,len)` by metis_tac[] >>
  qpat_x_assum `!aid base len. aid < sd.cs_next_id /\ _ ==> _`
    (qspecl_then [`aid`, `b`, `len`] mp_tac) >>
  qpat_x_assum `!aid b len. aid < sa.cs_next_id /\ _ ==> _`
    (qspecl_then [`aid`, `b`, `len`] mp_tac) >> simp[]
QED

Finalise compile_sha256_bytesm_frame

Theorem hash_take_word_to_bytes:
  n <= dimindex (:'a) DIV 8 ==>
  TAKE n (word_to_bytes (w:'a word) be) = word_to_bytes_aux n w be
Proof
  strip_tac >> irule LIST_EQ >> simp[LENGTH_TAKE_EQ] >>
  rpt strip_tac >> simp[EL_TAKE, word_to_bytes_def, EL_word_to_bytes_aux]
QED

Theorem method_id_word_mask:
  ((w:bytes32) >>> 224) << 224 =
  typed_val_to_w256 (BaseTV (BytesT (Fixed 4)))
    (BytesV (TAKE 4 (word_to_bytes w T)))
Proof
  simp[typed_val_to_w256_def, word_of_bytes_be_pad_right,
       word_of_bytes_be_def, hash_take_word_to_bytes] >>
  `word_of_bytes T (0w:bytes32) (word_to_bytes_aux 4 w T) =
     word_slice_alt 256 224 w` by
    (mp_tac (Q.SPECL [`4`, `w`] (Q.GENL [`n`, `w`]
        (INST_TYPE [alpha |-> ``:256``] word_of_bytes_word_to_bytes_aux_be))) >>
     simp[]) >>
  simp[] >>
  simp[word_slice_alt_def, fcpTheory.FCP_BETA] >>
  simp[fcpTheory.CART_EQ, word_lsl_def, word_lsr_def,
       fcpTheory.FCP_BETA] >> rpt strip_tac >>
  Cases_on `224 <= i` >> simp[]
QED

(* The selector mask is a read-only two-instruction suffix. *)
Theorem method_id_mask_run:
  emit_op SHR [Lit 224w; hash_op] sa = (sel_op, sm) /\
  emit_op SHL [Lit 224w; sel_op] sm = (word_op, sb) /\
  eval_operand hash_op s = SOME w ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand word_op t = SOME ((w >>> 224) << 224) /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[] >>
  simp[emitted_insts_def] >>
  CONV_TAC (DEPTH_CONV (REWR_CONV (GSYM APPEND_ASSOC))) >>
  simp[rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[run_inst_seq_def, step_SHR, step_SHL,
       eval_operand_def, lookup_var_update_var, bind_outputs_def] >>
  simp[stepInstBaseLib.simp_opcode_clause ``SHR``, mk_inst_def,
       exec_pure2_def, eval_operand_def, bind_outputs_def] >>
  simp[stepInstBaseLib.simp_opcode_clause ``SHL``, mk_inst_def,
       exec_pure2_def, eval_operand_def,
       bind_outputs_def, lookup_var_update_var] >>
  simp[dimword_def, update_var_def] >> rpt strip_tac >>
  gvs[not_fresh_at_def] >>
  first_assum (qspec_then `sa.cs_next_var + 1` assume_tac) >>
  first_assum (qspec_then `sa.cs_next_var` assume_tac) >> gvs[]
QED

Theorem method_id_mask_frame:
  emit_op SHR [Lit 224w; hash_op] sa = (sel_op, sm) /\
  emit_op SHL [Lit 224w; sel_op] sm = (word_op, sb) /\
  eval_operand hash_op s = SOME w /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    eval_operand word_op t = SOME
      (typed_val_to_w256 (BaseTV (BytesT (Fixed 4)))
        (BytesV (TAKE 4 (word_to_bytes w T)))) /\
    stmt_state_rel H ctx func cenv cx es t /\
    (t with vs_vars := s.vs_vars) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  strip_tac >> drule_all method_id_mask_run >> strip_tac >>
  qexists_tac `t` >> simp[GSYM method_id_word_mask] >>
  irule hash_readonly_state_rel >> goal_assum drule >> simp[]
QED

(* A length header followed by a single data word, used for short buffers. *)
Theorem hash_single_word_buffer_run:
  emit_void MSTORE [ptr_op; Lit (n2w n)] sa = ((), sh) /\
  emit_op ADD [ptr_op; Lit 32w] sh = (data_ptr, sd) /\
  emit_void MSTORE [data_ptr; val_op] sd = ((), sb) /\
  eval_operand ptr_op s = SOME (n2w b) /\
  eval_operand val_op s = SOME v /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  b + 32 < dimword (:256) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    t.vs_memory = (mstore (b + 32) v (mstore b (n2w n) s)).vs_memory /\
    (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s)
Proof
  simp[emit_void_def, emit_op_def, comp_bind_def, comp_ignore_bind_def,
       comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[] >>
  simp[emitted_insts_def] >>
  CONV_TAC (DEPTH_CONV (REWR_CONV (GSYM APPEND_ASSOC))) >>
  simp[rich_listTheory.DROP_LENGTH_APPEND] >>
  simp[Once run_inst_seq_def, stepInstBaseLib.simp_opcode_clause ``MSTORE``,
       mk_inst_def, eval_operand_def] >>
  `b < dimword (:256)` by decide_tac >>
  simp[exec_write2_def, eval_operand_def, w2n_n2w] >>
  `eval_operand ptr_op (mstore b (n2w n) s) = SOME (n2w b)` by
    (Cases_on `ptr_op` >> gvs[eval_operand_def, mstore_def, lookup_var_def]) >>
  simp[Once run_inst_seq_def, stepInstBaseLib.simp_opcode_clause ``ADD``,
       exec_pure2_def, eval_operand_def, bind_outputs_def] >>
  `eval_operand val_op
     (update_var (STRING #"%" (toString sa.cs_next_var)) (n2w b + 32w)
       (mstore b (n2w n) s)) = SOME v` by
    (Cases_on `val_op` >>
     gvs[eval_operand_def, lookup_var_update_var, not_fresh_at_def,
         mstore_def, lookup_var_def]) >>
  fs[word_add_n2w] >>
  simp[run_inst_seq_def, stepInstBaseLib.simp_opcode_clause ``MSTORE``,
       exec_write2_def, eval_operand_def, lookup_var_update_var, w2n_n2w] >>
  simp_tac (srw_ss()) [mstore_def, update_var_def, LET_THM] >>
  rpt strip_tac >>
  gvs[not_fresh_at_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  first_x_assum (qspec_then `sa.cs_next_var` mp_tac) >> simp[]
QED

Theorem hash_single_word_buffer_frame:
  emit_void MSTORE [ptr_op; Lit (n2w n)] sa = ((), sh) /\
  emit_op ADD [ptr_op; Lit 32w] sh = (data_ptr, sd) /\
  emit_void MSTORE [data_ptr; val_op] sd = ((), sb) /\
  eval_operand ptr_op s = SOME (n2w b) /\ eval_operand val_op s = SOME v /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\ b + 32 < dimword (:256) /\
  stmt_state_rel H ctx func cenv cx es s /\ local_ptrs_reserved cenv sa /\
  (!name off len. local_region cenv es.scopes s name off len ==>
     regions_disjoint b 64 off len) /\
  (cenv.ce_is_ctor ==> !src name tv iv off.
     (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
     FLOOKUP cenv.ce_module_vars (src,name) =
       SOME (ImmutableLoc off) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (tv,iv) ==>
     regions_disjoint b 64 off (type_memory_size tv)) ==>
  ?t. run_inst_seq (emitted_insts sa sb) s = OK t /\
    stmt_state_rel H ctx func cenv cx es t /\
    t.vs_memory = (mstore (b + 32) v (mstore b (n2w n) s)).vs_memory /\
    (t with <|vs_vars := s.vs_vars; vs_memory := s.vs_memory|>) = s /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!off len. regions_disjoint b 64 off len ==>
       mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory)
Proof
  strip_tac >> drule_all hash_single_word_buffer_run >> strip_tac >>
  `!off len. regions_disjoint b 64 off len ==>
     mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory` by
    (rpt strip_tac >> simp[] >>
     `mem_bytes_at off len (mstore (b+32) v (mstore b (n2w n) s)).vs_memory =
      mem_bytes_at off len (mstore b (n2w n) s).vs_memory` by
       (irule mstore_region_frame >> qexistsl_tac [`b`, `64`] >> simp[]) >>
     simp[] >> irule mstore_region_frame >>
     qexistsl_tac [`b`, `64`] >> simp[]) >>
  qexists_tac `t` >> simp[] >> irule literal_state_memory_frame >>
  qexists_tac `s` >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `t.vs_memory = _` (fn th => rewrite_tac[GSYM th]) >>
      qpat_x_assum `!off len. regions_disjoint b 64 off len ==> _` irule >>
      first_x_assum irule >> goal_assum drule) >>
  conj_tac
  >- (rpt strip_tac >> qpat_x_assum `!x. not_fresh_at sa x ==> _` irule >>
      gvs[local_ptrs_reserved_def] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >> drule_all local_ptrs_reserved_imm_base >> strip_tac >>
      qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x t = _` irule >>
      first_assum ACCEPT_TAC) >>
  conj_tac
  >- simp[immutableMemoryFrameTheory.immutable_mstore_capacity,
          arithmeticTheory.MAX_DEF] >>
  disch_tac >> rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
  qpat_x_assum `t.vs_memory = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `!off len. regions_disjoint b 64 off len ==> _` irule >>
  metis_tac[]
QED

Theorem hash_single_word_buffer_contents:
  LENGTH bs <= 32 /\ TAKE (LENGTH bs) (word_to_bytes_be v) = bs ==>
  val_in_memory (BaseTV (BytesT (Dynamic cap))) (BytesV bs) b
    (mstore (b + 32) v (mstore b (n2w (LENGTH bs)) s)).vs_memory
Proof
  strip_tac >> simp[val_in_memory_def] >> conj_tac
  >- simp[valueEncodingPropsTheory.mstore_mem_word_at_disjoint,
          valueEncodingPropsTheory.mstore_mem_word_at_same] >>
  irule hash_mstore_prefix >> simp[]
QED

Theorem hash_alloc_single_word_buffer_frame:
  compile_alloc_buffer 64 sa = (buf, sm) /\
  emit_void MSTORE [buf.buf_operand; Lit (n2w (LENGTH bs))] sm = ((), sh) /\
  emit_op ADD [buf.buf_operand; Lit 32w] sh = (data_ptr, sd) /\
  emit_void MSTORE [data_ptr; val_op] sd = ((), sb) /\
  eval_operand val_op s = SOME v /\
  (!x. val_op = Var x ==> not_fresh_at sa x) /\
  LENGTH bs <= 32 /\ TAKE (LENGTH bs) (word_to_bytes_be v) = bs /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 64w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) ==>
  ?t p. run_inst_seq (emitted_insts sa sb) s = OK t /\
    stmt_state_rel H ctx func cenv cx es t /\
    eval_operand buf.buf_operand t = SOME p /\
    FLOOKUP t.vs_allocas sa.cs_next_id = SOME (w2n p, 64) /\
    w2n p + 64 < dimword (:256) /\
    val_in_memory (BaseTV (BytesT (Dynamic cap))) (BytesV bs) (w2n p) t.vs_memory /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
      FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid off len. aid < sa.cs_next_id /\
      FLOOKUP s.vs_allocas aid = SOME (off,len) ==>
      mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory) /\
    (!n b sz. local_region cenv es.scopes s n b sz ==>
      mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
    (!n b sz. local_region cenv es.scopes t n b sz ==>
      regions_disjoint (w2n p) 64 b sz) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >>
  `64 < dimword (:256)` by simp[dimword_def] >>
  drule_all literal_alloc_buffer_run >> strip_tac >>
  rename1 `eval_operand buf.buf_operand allocated = SOME addr` >>
  `allocated.vs_labels = s.vs_labels` by
    (drule_all hash_alloc_buffer_labels >> simp[]) >>
  `eval_operand val_op allocated = SOME v` by
    (Cases_on `val_op` >> gvs[eval_operand_def] >> metis_tac[]) >>
  `sm.cs_next_var = sa.cs_next_var + 1 /\
   sm.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sm /\
   sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb` by
    (qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [data_ptr; val_op] _ = _` mp_tac >>
     qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [buf.buf_operand; _] _ = _` mp_tac >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_id_def, fresh_var_def, emit_def] >>
     rpt strip_tac >> gvs[emitted_insts_def,
          rich_listTheory.DROP_LENGTH_APPEND, rich_listTheory.DROP_APPEND1,
          rich_listTheory.DROP_APPEND2, APPEND_ASSOC]) >>
  `local_ptrs_reserved cenv sm` by
    (gvs[local_ptrs_reserved_def, not_fresh_at_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_ADD]) >>
  `!x. val_op = Var x ==> not_fresh_at sm x` by
    gvs[not_fresh_at_def] >>
  `w2n addr + 32 < dimword (:256)` by decide_tac >>
  `eval_operand buf.buf_operand allocated = SOME (n2w (w2n addr))` by simp[] >>
  `(cenv.ce_is_ctor ==> !src name tv iv off.
     (src = cenv.ce_module \/ IS_SOME (ALOOKUP cenv.ce_modules src)) /\
     FLOOKUP cenv.ce_module_vars (src,name) =
       SOME (ImmutableLoc off) /\
     FLOOKUP (case ALOOKUP es.immutables cx.txn.target of NONE => FEMPTY
       | SOME imms => get_source_immutables src imms) name =
       SOME (tv,iv) ==>
     regions_disjoint (w2n addr) 64 off (type_memory_size tv))` by
    (disch_tac >> rpt gen_tac >>
     disch_then (CONJUNCTS_THEN2 assume_tac strip_assume_tac) >>
     `immutable_alloca_sep func (cenv with ce_module := src) cx es allocated` by
       (fs[stmt_state_rel_def, optionTheory.IS_SOME_EXISTS] >>
        Cases_on `src = cenv.ce_module` >>
        gvs[compileEnvTheory.compile_env_component_equality] >> metis_tac[]) >>
     qpat_x_assum `immutable_alloca_sep _ (_ with ce_module := _) _ _ _` mp_tac >>
     simp[immutable_alloca_sep_def] >> strip_tac >>
     first_x_assum (drule_all_then strip_assume_tac) >>
     qpat_x_assum `!inst b sz. MEM inst _ /\ _ ==> _`
       (qspec_then `mk_inst sa.cs_next_id ALLOCA [Lit 64w]
         [STRING #"%" (toString sa.cs_next_var)]` mp_tac) >>
     simp[mk_inst_def, regions_disjoint_def] >> decide_tac) >>
  drule_all hash_single_word_buffer_frame >> strip_tac >>
  suspend "compose"
QED

Resume hash_alloc_single_word_buffer_frame[compose]:
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sm sb) allocated` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `t.vs_allocas = allocated.vs_allocas` by
    (qpat_x_assum `t with <|vs_vars := _; vs_memory := _|> = _`
      (mp_tac o Q.AP_TERM `\z. z.vs_allocas`) >> simp[]) >>
  `eval_operand buf.buf_operand t = SOME addr` by
    gvs[eval_operand_def] >>
  `val_in_memory (BaseTV (BytesT (Dynamic cap))) (BytesV bs)
     (w2n addr) t.vs_memory` by
    (simp[] >> irule hash_single_word_buffer_contents >> simp[]) >>
  `!n b sz. local_region cenv es.scopes s n b sz ==>
    mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `allocated`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `t.vs_memory = _` (fn th => rewrite_tac[GSYM th]) >>
     qpat_x_assum `allocated.vs_memory = _`
       (fn th => once_rewrite_tac[GSYM th]) >>
     qpat_x_assum `!off len. regions_disjoint _ _ off len ==> _` irule >>
     metis_tac[]) >>
  `!n b sz. local_region cenv es.scopes t n b sz ==>
     regions_disjoint (w2n addr) 64 b sz` by
    (rpt strip_tac >>
     `local_region cenv es.scopes allocated n b sz` by
       (irule exprSimPropsTheory.local_region_frame >> conj_tac
        >- (qexists_tac `func` >> gvs[stmt_state_rel_def, state_rel_def]) >>
        qexistsl [`sm`, `es.scopes`, `t`] >> simp[] >> metis_tac[]) >>
     qpat_x_assum `!name b len. local_region _ _ allocated _ _ _ ==> _`
       drule >> simp[]) >>
  `pure_frame cenv func es sa s t` by
    (match_mp_tac pure_frame_fresh_alloca >>
     qexistsl_tac [`sa.cs_next_id`, `[Lit 64w]`,
                   `[STRING #"%" (toString sa.cs_next_var)]`, `w2n addr`, `64`] >>
     rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (simp[] >> NO_TAC) >>
     rpt strip_tac >>
     qpat_x_assum `allocated.vs_memory = _` (fn th => once_rewrite_tac[GSYM th]) >>
     qpat_x_assum `!off len. regions_disjoint _ _ off len ==> _` irule >>
     fs[loweringStateRelDefsTheory.regions_disjoint_def] >> decide_tac) >>
  qexistsl_tac [`t`, `addr`] >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sm x` by gvs[not_fresh_at_def] >>
      qpat_x_assum `!x. not_fresh_at sm x ==> _` drule >>
      qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `t.vs_memory = _` (fn th => rewrite_tac[GSYM th]) >>
  qpat_x_assum `allocated.vs_memory = _` (fn th => once_rewrite_tac[GSYM th]) >>
  qpat_x_assum `!off len. regions_disjoint _ _ off len ==> _` irule >>
  qpat_x_assum `!aid b len. aid < sa.cs_next_id /\ _ ==> _` irule >>
  qexists_tac `aid` >> simp[]
QED

Finalise hash_alloc_single_word_buffer_frame

Theorem method_id_mask_prefix:
  TAKE 4 (word_to_bytes_be (((w:bytes32) >>> 224) << 224)) =
  TAKE 4 (word_to_bytes w T)
Proof
  rewrite_tac[method_id_word_mask] >>
  mp_tac (Q.SPECL [`TAKE 4 (word_to_bytes (w:bytes32) T)`, `Fixed 4`]
    (Q.GENL [`bs`, `bd`] typed_bytes_prefix)) >> simp[]
QED

Theorem method_id_dynamic_suffix_frame:
  emit_op SHR [Lit 224w; hash_op] sa = (sel_op, sm) /\
  emit_op SHL [Lit 224w; sel_op] sm = (word_op, sn) /\
  compile_alloc_buffer 64 sn = (buf, sp) /\
  emit_void MSTORE [buf.buf_operand; Lit 4w] sp = ((), sh) /\
  emit_op ADD [buf.buf_operand; Lit 32w] sh = (data_ptr, sd) /\
  emit_void MSTORE [data_ptr; word_op] sd = ((), sb) /\
  eval_operand hash_op s = SOME w /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sn.cs_next_id ALLOCA [Lit 64w]
    [STRING #"%" (toString sn.cs_next_var)]) (fn_insts func) ==>
  ?t p. run_inst_seq (emitted_insts sa sb) s = OK t /\
    stmt_state_rel H ctx func cenv cx es t /\
    eval_operand buf.buf_operand t = SOME p /\
    FLOOKUP t.vs_allocas sn.cs_next_id = SOME (w2n p,64) /\
    w2n p + 64 < dimword (:256) /\
    val_in_memory (BaseTV (BytesT (Dynamic 4)))
      (BytesV (TAKE 4 (word_to_bytes w T))) (w2n p) t.vs_memory /\
    (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s) /\
    (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
       FLOOKUP t.vs_allocas aid = SOME entry) /\
    (!aid off len. aid < sa.cs_next_id /\
       FLOOKUP s.vs_allocas aid = SOME (off,len) ==>
       mem_bytes_at off len t.vs_memory = mem_bytes_at off len s.vs_memory) /\
    (!nm lb sz. local_region cenv es.scopes s nm lb sz ==>
      mem_bytes_at lb sz t.vs_memory = mem_bytes_at lb sz s.vs_memory) /\
    (!n b sz. local_region cenv es.scopes t n b sz ==>
      regions_disjoint (w2n p) 64 b sz) /\
    pure_frame cenv func es sa s t
Proof
  strip_tac >> drule_all method_id_mask_frame >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sa sn) s = OK masked` >>
  `sn.cs_next_var = sa.cs_next_var + 2 /\
   sn.cs_next_id = sa.cs_next_id + 2 /\
   sn.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sn /\
   sb.cs_current_insts = sn.cs_current_insts ++ emitted_insts sn sb /\
   (!x. word_op = Var x ==> not_fresh_at sn x)` by
    (qpat_x_assum `emit_op SHR _ _ = _` mp_tac >>
     qpat_x_assum `emit_op SHL _ _ = _` mp_tac >>
     qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [data_ptr; word_op] _ = _` mp_tac >>
     qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [buf.buf_operand; _] _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def,
          fresh_id_def, fresh_var_def, emit_def] >> rpt strip_tac >>
     gvs[] >>
     simp[emitted_insts_def, not_fresh_at_def, toString_inj,
          rich_listTheory.DROP_LENGTH_APPEND, rich_listTheory.DROP_APPEND1,
          rich_listTheory.DROP_APPEND2, APPEND_ASSOC]) >>
  `local_ptrs_reserved cenv sn` by
    (gvs[local_ptrs_reserved_def, not_fresh_at_def] >>
     metis_tac[arithmeticTheory.LESS_EQ_TRANS, arithmeticTheory.LESS_EQ_ADD]) >>
  suspend "buffer"
QED

Resume method_id_dynamic_suffix_frame[buffer]:
  `masked.vs_allocas = s.vs_allocas /\ masked.vs_memory = s.vs_memory` by
    (qpat_x_assum `masked with vs_vars := _ = _`
      (mp_tac o Q.AP_TERM `\z. (z.vs_allocas,z.vs_memory)`) >> simp[]) >>
  `emit_void MSTORE
     [buf.buf_operand; Lit (n2w (LENGTH (TAKE 4 (word_to_bytes w T))))]
     sp = ((), sh)` by simp[] >>
  `LENGTH (TAKE 4 (word_to_bytes w T)) <= 32` by simp[] >>
  `TAKE (LENGTH (TAKE 4 (word_to_bytes w T)))
     (word_to_bytes_be
       (typed_val_to_w256 (BaseTV (BytesT (Fixed 4)))
         (BytesV (TAKE 4 (word_to_bytes w T))))) =
     TAKE 4 (word_to_bytes w T)` by
    simp[GSYM method_id_word_mask, method_id_mask_prefix] >>
  drule_all hash_alloc_single_word_buffer_frame >>
  disch_then (qspec_then `4` strip_assume_tac) >>
  `run_inst_seq (emitted_insts sa sb) s =
     run_inst_seq (emitted_insts sn sb) masked` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  `!nm lb sz. local_region cenv es.scopes s nm lb sz ==>
    mem_bytes_at lb sz t.vs_memory = mem_bytes_at lb sz s.vs_memory` by
    (match_mp_tac exprBopSimPropsTheory.local_regions_memory_tail >>
     qexistsl [`sa`, `es.scopes`, `masked`] >> gvs[] >> metis_tac[]) >>
  `pure_frame cenv func es sa s t` by
    (match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es`, `sn`, `masked`] >> simp[] >>
     rpt strip_tac >>
     qpat_x_assum `!x. not_fresh_at sa x ==> lookup_var x masked = _` drule >>
     simp[]) >>
  qexistsl_tac [`t`, `p`] >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      `not_fresh_at sn x` by gvs[not_fresh_at_def] >>
      qpat_x_assum `!x. not_fresh_at sn x ==> _` drule >>
      qpat_x_assum `!x. not_fresh_at sa x ==> _` drule >> simp[]) >>
  reverse conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  qpat_x_assum `!aid off len. aid < sn.cs_next_id /\ _ ==> _`
    (qspecl_then [`aid`, `off`, `len`] mp_tac) >> simp[]
QED

Finalise method_id_dynamic_suffix_frame

Theorem eval_exprs_single_literal:
  !cx la l es. eval_exprs cx [Literal la l] es = (INL [evaluate_literal l], es)
Proof
  rpt gen_tac >>
  rpt (simp[Once evaluate_def, bind_def, return_def, read_result_def])
QED

(* A literal signature is folded to the literal selector (#711). *)
Theorem compile_expr_method_id_literal:
  !cenv ty ann la l bs st.
    method_id_literal (Literal la l) = SOME bs ==>
    compile_expr cenv ty (Builtin ann MethodId [Literal la l]) st =
    compile_literal_vv ann (BytesL (TAKE 4 (Keccak_256_w64 bs))) st
Proof
  rpt strip_tac >>
  simp[compile_expr_builtin_dispatch, names_builtin_def] >>
  simp[Once (CONJUNCT1 (CONJUNCT2 compile_expr_raw_def)),
       compile_builtin_dispatch_body_def]
QED

(* The source hashes a literal signature to the selector the lowering
   folds it to. *)
Theorem eval_expr_method_id_literal:
  !cx ann la l bs es res es'.
    method_id_literal (Literal la l) = SOME bs /\
    eval_expr cx (Builtin ann MethodId [Literal la l]) es = (res, es') ==>
    es' = es /\ res = INL (Value (BytesV (TAKE 4 (Keccak_256_w64 bs))))
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, builtin_args_length_ok_def, eval_exprs_single_literal,
       bind_def, ignore_bind_def, type_check_def, assert_def, return_def,
       get_accounts_def, lift_sum_def, raise_def] >>
  Cases_on `l` >>
  gvs[method_id_literal_def, evaluate_literal_def, evaluate_builtin_def,
      is_self_codesize_def, return_def, raise_def]
QED

Theorem compile_method_id_literal_dynamic_vv_sim:
  !cenv la l. IS_SOME (method_id_literal (Literal la l)) ==>
    expr_vv_ok cenv (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l])
Proof
  rpt gen_tac >> strip_tac >>
  Cases_on `method_id_literal (Literal la l)` >> gvs[] >>
  rename1 `method_id_literal (Literal la l) = SOME bs` >>
  rw[expr_vv_ok_def] >>
  `expr_sim_pre cenv cx env
     (Literal (BaseT (BytesT (Dynamic 4)))
       (BytesL (TAKE 4 (Keccak_256_w64 bs)))) es` by
    (gvs[expr_sim_pre_def] >>
     simp[well_typed_expr_def, well_typed_literal_def,
       well_formed_type_def, byte_widths_expr_def, alloc_limits_expr_def,
       type_alloc_ok_def, type_memory_bytes_def,
       literal_alloc_ok_def, vyperTypeCallGraphTheory.int_calls_expr_def,
       supportedExprTraverseTheory.expr_has_evm_run_thm, type_bits_def,
       vfmConstantsTheory.word_size_def, vyperValueTheory.evaluate_type_def,
       vyperValueTheory.compatible_bound_def, vyperValueTheory.type_slot_size_def,
       wordsTheory.dimword_def, LENGTH_TAKE,
       vyperTypeBytesCryptoTheory.LENGTH_Keccak_256_w64,
       supportedExprTraverseTheory.supported_expr_exists_def,
       supportedProgramTheory.expr_abi_decode_target_root_def,
       exprSimHypsDefsTheory.const_name_root_def]) >>
  `expr_vv_ok cenv (Literal (BaseT (BytesT (Dynamic 4)))
     (BytesL (TAKE 4 (Keccak_256_w64 bs))))` by
    (irule compile_literal_other_vv_sim >> simp[is_word_type_def]) >>
  qpat_x_assum `expr_vv_ok _ _` (mp_tac o REWRITE_RULE [expr_vv_ok_def]) >>
  disch_then drule >> disch_then (qspecl_then [`ctx`, `func`, `ty`] mp_tac) >>
  qabbrev_tac `lit = Literal (BaseT (BytesT (Dynamic 4)))
    (BytesL (TAKE 4 (Keccak_256_w64 bs)))` >>
  `eval_expr cx (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) =
   eval_expr cx lit` by
    (simp[FUN_EQ_THM, Abbr `lit`] >> gen_tac >>
     Cases_on `eval_expr cx
       (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) x` >>
     drule_all eval_expr_method_id_literal >> strip_tac >> gvs[] >>
     simp[Once evaluate_def, return_def, evaluate_literal_def]) >>
  `!st. compile_expr cenv ty
          (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) st =
        compile_expr cenv ty lit st` by
    gvs[compile_expr_method_id_literal, compile_expr_def, Abbr `lit`,
        expr_type_def] >>
  `!(H : (bool # bytes32 # type_value) list # num list). vv_post H ctx func cenv cx
     (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [Literal la l]) =
   vv_post H ctx func cenv cx lit` by
    simp[FUN_EQ_THM, vv_post_def, Abbr `lit`, expr_type_def,
         supportedExprTraverseTheory.expr_has_effect_def,
         supportedExprTraverseTheory.supported_expr_exists_def,
         supportedExprTraverseTheory.expr_effect_root_def] >>
  simp[expr_vv_sim_def]
QED

(* Typed postconditions expose the representation needed by hash suffixes. *)
Theorem hash_fixed_post_view:
  expr_post H ctx func cenv cx e es sa sm s0 es' (BytesV bs) op s /\
  expr_type e = BaseT (BytesT (Fixed m)) /\
  value_has_type (BaseTV (BytesT (Fixed m))) (BytesV bs) /\ m <= 32 ==>
  ?w. eval_operand op s = SOME w /\ LENGTH bs = m /\
      TAKE (LENGTH bs) (word_to_bytes_be w) = bs
Proof
  strip_tac >>
  `LENGTH bs = m` by gvs[vyperTypingTheory.value_has_type_def] >>
  gvs[expr_post_def, expr_val_rel_def, is_word_type_def,
      vyperValueTheory.evaluate_type_def] >>
  irule typed_bytes_prefix >> simp[]
QED


(* Containment is independent of the particular straight-line suffix. *)
Theorem hash_emitted_inst_mem:
  fn_has_code sa sb func /\ MEM inst (emitted_insts sa sb) ==>
  MEM inst (fn_insts func)
Proof
  strip_tac >>
  gvs[fn_has_code_def, IS_PREFIX_APPEND] >>
  irule lookup_block_fn_insts >> goal_assum (drule_at Any) >>
  gvs[emitted_insts_def, MEM_APPEND] >>
  metis_tac[rich_listTheory.MEM_DROP_IMP]
QED

Theorem compile_hash_singleton:
  (bt = Keccak256 \/ bt = Sha256) ==>
  compile_expr cenv ty (Builtin ann bt [e]) sa =
    (let (v,sm) = lower_value compile_expr cenv (expr_type e) e sa in
     as_stack_val ann
       (if is_bytestring_type (expr_type e) then
          (if bt = Keccak256 then compile_keccak256_bytes v sm
           else compile_sha256_bytes v sm)
        else case expr_type e of
          BaseT (BytesT (Fixed m)) =>
            (if bt = Keccak256 then compile_keccak256_bytesm v m sm
             else compile_sha256_bytesm v m sm)
        | _ => (if bt = Keccak256 then compile_keccak256_word v sm
                else compile_sha256_word v sm)))
Proof
  strip_tac >> gvs[] >>
  `~names_builtin Keccak256 [e] /\ ~names_builtin Sha256 [e]` by
    (Cases_on `e` >> simp[names_builtin_def]) >>
  simp[compile_expr_builtin_dispatch] >>
  simp[Once (CONJUNCT1 (CONJUNCT2 compile_expr_raw_def)),
       compile_builtin_dispatch_body_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[exprBopLoweringTheory.lower_value_child_call, vyperASTTheory.expr_size_def, list_size_def,
       basicSizeTheory.option_size_def] >>
  Cases_on `is_bytestring_type (expr_type e)` >> simp[] >>
  Cases_on `expr_type e` >> simp[] >>
  rename1 `expr_type e = BaseT b` >> Cases_on `b` >> simp[] >>
  rename1 `expr_type e = BaseT (BytesT bd)` >> Cases_on `bd` >> simp[]
QED

Theorem compile_method_id_singleton_runtime:
  method_id_literal e = NONE ==>
  compile_expr cenv ty (Builtin ann MethodId [e]) sa =
    (let (v,sm) = lower_value compile_expr cenv (expr_type e) e sa in
     if ann = BaseT (BytesT (Fixed 4)) then
       as_stack_val ann (compile_method_id_runtime (expr_type e) v T sm)
     else as_ptr_val ann LocMemory
       (compile_method_id_runtime (expr_type e) v F sm))
Proof
  strip_tac >>
  `~names_builtin MethodId [e]` by (Cases_on `e` >> simp[names_builtin_def]) >>
  simp[compile_expr_builtin_dispatch] >>
  simp[Once (CONJUNCT1 (CONJUNCT2 compile_expr_raw_def)),
       compile_builtin_dispatch_body_def] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  simp[exprBopLoweringTheory.lower_value_child_call,
       vyperASTTheory.expr_size_def, list_size_def, basicSizeTheory.option_size_def] >>
  pairarg_tac >> simp[] >> Cases_on `ann = BaseT (BytesT (Fixed 4))` >> simp[]
QED

Theorem hash_suffix_appends:
  (!v. cs_appends (compile_keccak256_bytes v)) /\
  (!v m. cs_appends (compile_keccak256_bytesm v m)) /\
  (!v. cs_appends (compile_sha256_bytes v)) /\
  (!v m. cs_appends (compile_sha256_bytesm v m)) /\
  (!ty v fixed. cs_appends (compile_method_id_runtime ty v fixed))
Proof
  `!n. cs_appends (compile_alloc_buffer n)` by
    (rw[contextTheory.compile_alloc_buffer_def] >>
     irule cs_appends_bind >> simp[cs_appends_emit_helpers, cs_appends_return]) >>
  `!v. cs_appends (compile_keccak256_word v)` by
    (rw[compile_keccak256_word_def] >>
     rpt (FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
          rw[cs_appends_emit_helpers, cs_appends_return])) >>
  rpt conj_tac >> rpt gen_tac >>
  rw[compile_keccak256_bytes_def, compile_keccak256_bytesm_def,
     compile_sha256_bytes_def, compile_sha256_bytesm_def,
     compile_method_id_runtime_def, compile_method_id_hash_def] >>
  rpt (FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
       rw[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `ty` >> simp[compile_method_id_hash_def, compile_keccak256_bytes_def] >>
  rpt (FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
       rw[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `b` >> simp[compile_method_id_hash_def, compile_keccak256_bytes_def] >>
  rpt (FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
       rw[cs_appends_emit_helpers, cs_appends_return]) >>
  Cases_on `b'` >> simp[compile_method_id_hash_def,
    compile_keccak256_bytes_def, compile_keccak256_bytesm_def] >>
  rpt (FIRST [irule cs_appends_bind, irule cs_appends_ignore_bind] >>
       rw[cs_appends_emit_helpers, cs_appends_return])
QED

Theorem hash_fixed_alloca_code:
  (if sha then compile_sha256_bytesm v m sa
   else compile_keccak256_bytesm v m sa) = (op,sb) /\
  fn_has_code sa sb func ==>
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  (sha ==> MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 1))]) (fn_insts func))
Proof
  strip_tac >> Cases_on `sha` >> gvs[] >>
  qpat_x_assum `_ = (op,sb)` mp_tac >>
  simp[compile_sha256_bytesm_def, compile_keccak256_bytesm_def,
    contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def,
    fresh_id_def, fresh_var_def, emit_def] >> strip_tac >> gvs[] >>
  rpt strip_tac >> irule hash_emitted_inst_mem >>
  goal_assum (drule_at Any) >>
  simp[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> simp[]
QED

Theorem hash_sha256_memory_alloca_code:
  compile_sha256_bytes v sa = (op,sb) /\ fn_has_code sa sb func ==>
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 2))]) (fn_insts func)
Proof
  strip_tac >> qpat_x_assum `compile_sha256_bytes _ _ = _` mp_tac >>
  simp[compile_sha256_bytes_def, contextTheory.compile_alloc_buffer_def,
    emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
    comp_return_def, fresh_id_def, fresh_var_def, emit_def] >>
  strip_tac >> gvs[] >> irule hash_emitted_inst_mem >>
  goal_assum (drule_at Any) >> simp[emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> simp[]
QED

Theorem hash_unary_suffix_cut:
  lower_value compile_expr cenv ty e sa = (v,sm) /\
  cs_appends code /\ code sm = (op,sb) /\
  fn_has_code sa sb func /\ local_ptrs_reserved cenv sa ==>
  cs_extends sa sm /\ cs_extends sm sb /\
  fn_has_code sa sm func /\ fn_has_code sm sb func /\
  local_ptrs_reserved cenv sm
Proof
  strip_tac >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  `cs_extends sm sb` by metis_tac[cs_appends_def] >>
  `fn_has_code sa sm func /\ fn_has_code sm sb func` by
    metis_tac[fn_has_code_split] >>
  `local_ptrs_reserved cenv sm` by
    metis_tac[local_ptrs_reserved_next_var] >>
  simp[]
QED

Theorem hash_method_id_runtime_cut:
  compile_method_id_runtime ty v fixed sa = (op,sb) ==>
  ?hash sm sel sn word sp.
    compile_method_id_hash ty v sa = (hash,sm) /\
    emit_op SHR [Lit 224w; hash] sm = (sel,sn) /\
    emit_op SHL [Lit 224w; sel] sn = (word,sp) /\
    (if fixed then op = word /\ sb = sp
     else ?buf sh data sd st.
       compile_alloc_buffer 64 sp = (buf,sh) /\
       emit_void MSTORE [buf.buf_operand; Lit 4w] sh = ((),st) /\
       emit_op ADD [buf.buf_operand; Lit 32w] st = (data,sd) /\
       emit_void MSTORE [data; word] sd = ((),sb) /\
       op = buf.buf_operand)
Proof
  simp[compile_method_id_runtime_def, comp_bind_def,
       comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >>
  Cases_on `fixed` >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[comp_return_def] >>
  metis_tac[]
QED

Theorem hash_method_id_hash_appends:
  cs_appends (compile_method_id_hash ty v)
Proof
  Cases_on `ty` >> simp[compile_method_id_hash_def, hash_suffix_appends] >>
  rename1 `compile_method_id_hash (BaseT bty) v` >> Cases_on `bty` >>
  simp[compile_method_id_hash_def, hash_suffix_appends] >>
  rename1 `compile_method_id_hash (BaseT (BytesT bd)) v` >> Cases_on `bd` >>
  simp[compile_method_id_hash_def, hash_suffix_appends]
QED

Theorem hash_method_id_hash_cut:
  compile_method_id_runtime ty v fixed sa = (op,sb) /\
  compile_method_id_hash ty v sa = (hash,sm) /\
  fn_has_code sa sb func ==>
  cs_extends sa sm /\ cs_extends sm sb /\
  fn_has_code sa sm func /\ fn_has_code sm sb func
Proof
  strip_tac >>
  `cs_extends sa sm` by
    metis_tac[hash_method_id_hash_appends, cs_appends_def] >>
  `cs_extends sm sb` by
    (qpat_x_assum `compile_method_id_runtime _ _ _ _ = _` mp_tac >>
     simp[compile_method_id_runtime_def, comp_bind_def] >>
     rpt (pairarg_tac >> gvs[]) >> Cases_on `fixed` >>
     simp[contextTheory.compile_alloc_buffer_def,
          comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >> gvs[] >>
     gvs[emit_op_def, emit_void_def, comp_bind_def, comp_ignore_bind_def,
         comp_return_def, fresh_id_def, fresh_var_def, emit_def,
         cs_extends_def] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[IS_PREFIX_APPEND]) >>
  metis_tac[fn_has_code_split]
QED

Theorem hash_method_id_output_alloca_code:
  compile_alloc_buffer 64 sa = (buf,sm) /\
  emit_void MSTORE [buf.buf_operand; Lit 4w] sm = ((),sn) /\
  emit_op ADD [buf.buf_operand; Lit 32w] sn = (data,sp) /\
  emit_void MSTORE [data; word] sp = ((),sb) /\
  fn_has_code sa sb func ==>
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 64w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func)
Proof
  strip_tac >> irule hash_emitted_inst_mem >>
  goal_assum (drule_at Any) >>
  gvs[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def,
      fresh_id_def, fresh_var_def, emit_def, emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >> simp[]
QED

Theorem hash_method_id_mask_cut:
  emit_op SHR [Lit 224w; hash] sa = (sel,sm) /\
  emit_op SHL [Lit 224w; sel] sm = (word,sn) /\
  compile_alloc_buffer 64 sn = (buf,sp) /\
  emit_void MSTORE [buf.buf_operand; Lit 4w] sp = ((),sh) /\
  emit_op ADD [buf.buf_operand; Lit 32w] sh = (data,sd) /\
  emit_void MSTORE [data; word] sd = ((),sb) /\
  fn_has_code sa sb func ==>
  fn_has_code sa sn func /\ fn_has_code sn sb func /\
  MEM (mk_inst sn.cs_next_id ALLOCA [Lit 64w]
    [STRING #"%" (toString sn.cs_next_var)]) (fn_insts func)
Proof
  strip_tac >>
  `cs_extends sa sn /\ cs_extends sn sb` by
    (gvs[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
         comp_bind_def, comp_ignore_bind_def, comp_return_def,
         fresh_id_def, fresh_var_def, emit_def, cs_extends_def] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[IS_PREFIX_APPEND]) >>
  `fn_has_code sa sn func /\ fn_has_code sn sb func` by
    metis_tac[fn_has_code_split] >> simp[] >>
  drule_all hash_method_id_output_alloca_code >> simp[]
QED

(* A frame reads its end env only through its scopes. *)
Theorem wb_frame_outcomes:
  wb_frame cenv es (es' with outcomes := oc) sa s0 s <=>
  wb_frame cenv es es' sa s0 s
Proof
  simp[wb_frame_def, locals_kept_def]
QED

(* A straight-line suffix protects every older allocation, a stronger frame
   than the expression judgment needs. *)
Theorem wb_frame_allocating_tail:
  wb_frame cenv es es' sa s0 s /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  (!x. not_fresh_at sm x ==> lookup_var x t = lookup_var x s) /\
  (!aid entry. FLOOKUP s.vs_allocas aid = SOME entry ==>
     FLOOKUP t.vs_allocas aid = SOME entry) /\
  (!aid b sz. aid < sm.cs_next_id /\
     FLOOKUP s.vs_allocas aid = SOME (b,sz) ==>
     mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) /\
  local_ptrs_reserved cenv sa /\ MAP FDOM es.scopes = MAP FDOM scopes /\
  (!n b sz. local_region cenv scopes s n b sz ==>
     mem_bytes_at b sz t.vs_memory = mem_bytes_at b sz s.vs_memory) ==>
  wb_frame cenv es es' sa s0 t
Proof
  simp[wb_frame_def] >> strip_tac >> conj_tac
  >- (rpt strip_tac >> metis_tac[freshWritesTheory.not_fresh_at_mono]) >>
  reverse conj_tac
  >- ((* the locals: their regions at s0 are their regions at s *)
      irule locals_kept_regions_tail >> qexists_tac `s` >>
      reverse conj_tac >- first_assum ACCEPT_TAC >>
      rpt strip_tac >> rename1 `local_region _ _ _ nm lb lsz` >>
      qpat_x_assum `!n b sz. local_region _ _ _ n b sz ==> _` irule >>
      qexists_tac `nm` >>
      irule exprSimPropsTheory.local_region_frame_fwd >>
      qexistsl [`s0`, `sa`, `es.scopes`] >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `FLOOKUP s.vs_allocas aid = SOME (off,sz)` by metis_tac[] >>
  `aid < sm.cs_next_id` by decide_tac >>
  metis_tac[]
QED

Theorem vv_post_frame_intro:
  post_value_type cenv e = expr_type e /\
  stmt_state_rel H ctx func cenv cx es' t /\
  storage_well_formed_on cx es' (FST H) /\
  vv_holds cenv cx (expr_type e) tv vv es' t /\
  vv_at cenv cx (expr_type e) sa sb es' tv vv t /\
  vv_place_ptr cenv cx es' t tv vv /\
  (~expr_has_effect e ==> vv_storage_live H cx vv es' t) /\
  wb_frame cenv es es' sa s0 t /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 t) ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' tv vv t
Proof
  simp[vv_post_def, wb_frame_def] >> metis_tac[]
QED

Theorem vv_place_ptr_select_step:
  !cenv cx env t r ty ptv p sb j etv ee child ee' q ann w dst ann'.
    expr_sim_inv cenv cx env t /\
    eval_result_typed (env,cx,t) r (Type ty) /\
    evaluate_type (get_tenv cx) ty = SOME ptv /\
    ((p.ptr_location = LocMemory \/ p.ptr_location = LocCode) ==>
     mem_step_offset ptv sb = SOME (j,etv)) /\
    ee.scopes = t.scopes /\ ee.immutables = t.immutables /\
    (!tr slot vt. r <> PlaceR (StoragePlace tr slot vt)) /\
    select_result cx ty r sb ee = (INL child,ee') /\
    vv_place_ptr cenv cx ee q r (LocatedValue ann p) /\
    eval_operand p.ptr_operand q = SOME w /\
    eval_operand dst q = SOME (w + n2w j) ==>
    vv_place_ptr cenv cx ee q child (LocatedValue ann' (mk_ptr dst p.ptr_location))
Proof
  rpt gen_tac >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    fs[exprSimHypsDefsTheory.expr_sim_inv_def, env_consistent_def,
       env_context_consistent_def] >>
  Cases_on `r` >> gvs[eval_result_typed_def]
  >- gvs[select_result_def, bind_def, return_def, lift_option_type_def,
         lift_sum_def, raise_def, AllCaseEqs()] >>
  rename1 `PlaceR pl` >> Cases_on `pl`
  >- metis_tac[]
  >- (rename1 `MemoryPlace id path` >>
      `child = PlaceR (MemoryPlace id (path ++ [sb]))` by
        gvs[select_result_def, extend_place_def, bind_def, return_def,
            lift_sum_def, raise_def, ignore_bind_def, AllCaseEqs(),
            extend_memory_place_def] >>
      qpat_x_assum `runtime_place_typed _ _ _ _` mp_tac >>
      simp[runtime_place_typed_def, place_type_value_def,
           get_scopes_def, bind_def, lift_option_type_def, return_def, raise_def,
           AllCaseEqs()] >> strip_tac >>
      rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def]) >>
      rename1 `lookup_scopes id _ = SOME entry` >>
      qpat_x_assum `vv_place_ptr _ _ _ _ (PlaceR _) _` mp_tac >>
      simp[vv_place_ptr_def] >> strip_tac >>
      rename1 `cenv.ce_var_type id = SOME t0` >>
      `evaluate_type (get_tenv cx) t0 = SOME entry.type` by
        (fs[exprSimHypsDefsTheory.expr_sim_inv_def, env_consistent_def,
            env_scopes_consistent_def] >>
         `?ty1. FLOOKUP env.var_types id = SOME ty1` by
           (qpat_x_assum `!id entry. lookup_scopes _ _ = SOME _ ==> IS_SOME _`
              drule >> simp[optionTheory.IS_SOME_EXISTS]) >>
         `cenv.ce_var_type id = SOME ty1` by res_tac >>
         `evaluate_type (get_tenv cx) ty1 = SOME entry.type` by res_tac >>
         gvs[]) >>
      gvs[] >>
      drule exprSimPropsTheory.mem_path_offset_sound >> strip_tac >> gvs[] >>
      drule_all exprSimPropsTheory.mem_path_offset_snoc >> strip_tac >>
      qpat_x_assum `mem_path_offset _ (_ ++ _) = _` mp_tac >>
      qpat_x_assum `eval_operand dst _ = _` mp_tac >>
      simp[GSYM wordsTheory.WORD_ADD_ASSOC, wordsTheory.word_add_n2w] >>
      rpt strip_tac >>
      simp[vv_place_ptr_def, contextTheory.mk_ptr_def] >>
      metis_tac[]) >>
  rename1 `ImmutablePlace src id path` >>
  `child = PlaceR (ImmutablePlace src id (path ++ [sb]))` by
    gvs[select_result_def, extend_place_def, bind_def, return_def,
        lift_sum_def, raise_def, ignore_bind_def, AllCaseEqs(),
        extend_memory_place_def] >>
  qpat_x_assum `runtime_place_typed _ _ _ _` mp_tac >>
  simp[runtime_place_typed_def, place_type_value_def,
       get_immutables_def, get_address_immutables_def, bind_def,
       lift_option_type_def, return_def, raise_def, AllCaseEqs()] >> strip_tac >>
  rpt (BasicProvers.FULL_CASE_TAC >> gvs[return_def, raise_def]) >>
  qpat_x_assum `vv_place_ptr _ _ _ _ (PlaceR _) _` mp_tac >>
  simp[vv_place_ptr_def] >> strip_tac >>
  gvs[] >>
  drule exprSimPropsTheory.mem_path_offset_sound >> strip_tac >> gvs[] >>
  drule_all exprSimPropsTheory.mem_path_offset_snoc >> strip_tac >>
  qpat_x_assum `mem_path_offset _ (_ ++ _) = _` mp_tac >>
  qpat_x_assum `eval_operand dst _ = _` mp_tac >>
  simp[wordsTheory.word_add_n2w, GSYM arithmeticTheory.ADD_ASSOC] >>
  rpt strip_tac >>
  simp[vv_place_ptr_def, contextTheory.mk_ptr_def] >>
  metis_tac[]
QED

Theorem vv_post_word_intro:
  stmt_state_rel H ctx func cenv cx es' s /\ is_word_type (expr_type e) /\
  storage_well_formed_on cx es' (FST H) /\
  (?w. eval_operand op s = SOME w /\
    !tv. evaluate_type (get_tenv cx) (expr_type e) = SOME tv ==>
         w = typed_val_to_w256 tv v) /\
  wb_frame cenv es es' sa s0 s /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' (Value v) (StackValue ty op) s
Proof
  strip_tac >> irule vv_post_frame_intro >>
  simp[post_value_type_word, vv_holds_def, vv_at_def, expr_val_rel_def, expr_val_at_def,
       read_result_def, return_def] >>
  metis_tac[]
QED

Theorem hash_run_frag:
  same_blocks sa sb /\ sb.cs_current_insts = sa.cs_current_insts ++ insts /\
  emitted_insts sa sb = insts /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode) insts /\
  (!s. P s ==> ?t. run_inst_seq insts s = OK t /\
     Q (t with vs_inst_idx := LENGTH sb.cs_current_insts)) ==>
  frag_exec ctx sa sb P Q R
Proof
  strip_tac >> irule frag_exec_run_inst_seq >>
  gvs[same_blocks_def, IS_PREFIX_APPEND] >> metis_tac[]
QED

(* Runtime errors accept any abort; no successful post-state is required. *)
Theorem hash_abort_frag:
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb) /\
  (!s. P s ==> ?a t. run_inst_seq (emitted_insts sa sb) s = Abort a t) ==>
  frag_exec ctx sa sb P Q
    (expr_exit (INR (Error (RuntimeError "precompile failed"))))
Proof
  strip_tac >> irule frag_exec_run_inst_seq >>
  gvs[same_blocks_def, IS_PREFIX_APPEND] >> rpt strip_tac >>
  disj2_tac >> first_x_assum drule >> strip_tac >>
  qexistsl [`a`, `t`] >> simp[expr_exit_def]
QED

Theorem vv_post_allocated_memory_intro:
  post_value_type cenv e = expr_type e /\
  ~is_word_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME tv /\
  val_wf tv v /\ val_in_memory tv v (w2n w) s.vs_memory /\
  stmt_state_rel H ctx func cenv cx es' s /\
  storage_well_formed_on cx es' (FST H) /\
  p.ptr_location = LocMemory /\ eval_operand p.ptr_operand s = SOME w /\
  EVERY (\op. IS_SOME (eval_operand op s)) p.ptr_refs /\
  FLOOKUP s.vs_allocas aid = SOME (b,sz) /\
  sa.cs_next_id <= aid /\ aid < sb.cs_next_id /\
  b <= w2n w /\ w2n w + val_footprint tv v <= b + sz /\
  (!n lb lsz. local_region cenv es'.scopes s n lb lsz ==>
     b + sz <= lb \/ lb + lsz <= b) /\
  wb_frame cenv es es' sa s0 s /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' (Value v)
    (LocatedValue (expr_type e) p) s
Proof
  strip_tac >> irule vv_post_frame_intro >>
  simp[vv_holds_def, vv_at_def, read_result_def, return_def] >>
  disj1_tac >> qexistsl [`aid`, `b`, `sz`] >> simp[] >>
  first_assum ACCEPT_TAC
QED

(* Forced base-typed operands have the corresponding value type. *)
Theorem expr_body_pre_base_result:
  expr_body_pre cenv cx env e es /\ expr_type e = BaseT bt /\
  (do r <- eval_expr cx e; read_result cx r od) es = (res,es') ==>
  expr_sim_inv cenv cx env es' /\ expr_res_ok res /\
  !v. res = INL v ==> value_has_type (BaseTV bt) v
Proof
  strip_tac >> drule_all expr_body_pre_eval >> strip_tac >>
  `env.type_defs = get_tenv cx` by
    gvs[expr_body_pre_def, expr_sim_inv_def, env_consistent_def,
        env_context_consistent_def] >>
  drule_all expr_body_pre_res_ok >> strip_tac >> simp[] >>
  rpt strip_tac >> first_x_assum drule >>
  simp[expr_result_typed_def, expr_runtime_typed_def,
       value_result_typed_def, value_runtime_typed_def,
       vyperValueTheory.evaluate_type_def] >>
  Cases_on `bt` >> gvs[AllCaseEqs()] >> metis_tac[]
QED

Theorem eval_expr_unary_builtin_cases:
  ~precompile_builtin bt /\ bt <> Len /\ ~is_self_codesize bt [e] /\
  builtin_args_length_ok bt 1 /\
  eval_expr cx (Builtin ann bt [e]) es = (res,es') ==>
  (?exc. (do r <- eval_expr cx e; read_result cx r od) es = (INR exc,es') /\ res = INR exc) \/
  ?v. (do r <- eval_expr cx e; read_result cx r od) es = (INL v,es') /\
    res = (case builtin_result cx es'.accounts ann bt [expr_type e] [v] of
             INL v => INL (Value v) | INR exc => INR exc)
Proof
  strip_tac >>
  `bt <> Bop In /\ bt <> Bop NotIn` by
    (rpt strip_tac >> gvs[vyperContextTheory.builtin_args_length_ok_def]) >>
  `bt <> Env MsgGas` by (strip_tac >> gvs[builtin_args_length_ok_def]) >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def] >>
  Cases_on `eval_exprs cx [e] es` >>
  rename1 `eval_exprs cx [e] es = (rr, es1)` >>
  drule eval_exprs_cons_cases >> strip_tac >> gvs[eval_exprs_nil] >>
  simp[bind_def, return_def, get_accounts_def, lift_sum_def,
       builtin_result_def, AllCaseEqs(), precompile_call_success_not_builtin,
       ignore_bind_def] >>
  rpt strip_tac >> gvs[bind_def, AllCaseEqs()] >>
  gvs[is_self_codesize_def] >>
  Cases_on `evaluate_builtin cx es1.accounts ann bt [expr_type e] [v]` >>
  gvs[return_def, raise_def] >> metis_tac[]
QED

Theorem eval_expr_sha256_cases:
  eval_expr cx (Builtin ann Sha256 [e]) es = (res,es') ==>
  (?exc. (do r <- eval_expr cx e; read_result cx r od) es = (INR exc,es') /\ res = INR exc) \/
  ?v es1. (do r <- eval_expr cx e; read_result cx r od) es = (INL v,es1) /\
    (case builtin_result cx es1.accounts ann Sha256 [expr_type e] [v] of
       INR exc => res = INR exc /\ es' = es1
     | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od) es1 = (res,es'))
Proof
  strip_tac >>
  qpat_x_assum `eval_expr _ _ _ = _` mp_tac >>
  simp[Once evaluate_def, bind_def, ignore_bind_def, type_check_def,
       assert_def, return_def, raise_def, builtin_args_length_ok_def] >>
  Cases_on `eval_exprs cx [e] es` >>
  rename1 `eval_exprs cx [e] es = (rr, es1)` >>
  drule eval_exprs_cons_cases >> strip_tac >> gvs[eval_exprs_nil] >>
  simp[bind_def, return_def, get_accounts_def, lift_sum_def,
       builtin_result_def, AllCaseEqs(), ignore_bind_def] >>
  rpt strip_tac >> gvs[bind_def, AllCaseEqs()] >>
  Cases_on `evaluate_builtin cx es1.accounts ann Sha256 [expr_type e] [v]` >>
  gvs[return_def, raise_def, ignore_bind_def, bind_def,
      is_self_codesize_def] >> metis_tac[]
QED

Theorem sha256_source_outcome_step:
  precompile_call_success Sha256 [v] es =
    case es.outcomes of
      NONE => (INL (),es)
    | SOME [] => (INR (Error (RuntimeError "precompile failed")),es)
    | SOME (outcome::rest) =>
        (if call_outcome_success outcome then INL ()
         else INR (Error (RuntimeError "precompile failed")),
         SND (take_call_outcome NONE 2w (precompile_input Sha256 [v]) NONE es))
Proof
  Cases_on `es.outcomes` >> simp[precompile_call_success_def, return_def] >>
  rename1 `SOME os` >> Cases_on `os` >>
  simp[check_def, assert_def, return_def, raise_def, bind_def,
       take_call_outcome_def, take_request_outcome_def, call_outcome_request_def,
       precompile_address_def, take_outcome_def, computed_precompile_def] >>
  Cases_on `call_outcome_success h` >> simp[assert_def, return_def, raise_def]
QED

Theorem sha256_typed_builtin_result:
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v ==>
  ?r. builtin_result cx accounts (BaseT (BytesT (Fixed 32)))
    Sha256 [expr_type e] [v] = INL r
Proof
  strip_tac >> Cases_on `bty` >> gvs[is_bytes_or_string_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  simp[builtin_result_def, evaluate_builtin_def]
QED

Theorem eval_expr_unary_builtin_action:
  ~precompile_builtin bt /\ bt <> Len /\ ~is_self_codesize bt [e] /\
  builtin_args_length_ok bt 1 ==>
  eval_expr cx (Builtin ann bt [e]) =
  bind (bind (eval_expr cx e) (read_result cx))
    (\v es. ((case builtin_result cx es.accounts ann bt [expr_type e] [v] of
                INL w => INL (Value w) | INR exc => INR exc), es))
Proof
  strip_tac >> pure_rewrite_tac[FUN_EQ_THM] >> gen_tac >>
  Cases_on `eval_expr cx (Builtin ann bt [e]) x` >>
  drule_all eval_expr_unary_builtin_cases >> strip_tac >> gvs[bind_def]
QED

Theorem eval_expr_sha256_action:
  eval_expr cx (Builtin ann Sha256 [e]) =
  bind (bind (eval_expr cx e) (read_result cx))
    (\v es1. case builtin_result cx es1.accounts ann Sha256 [expr_type e] [v] of
       INR exc => (INR exc, es1)
     | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od) es1)
Proof
  pure_rewrite_tac[FUN_EQ_THM] >> gen_tac >>
  Cases_on `eval_expr cx (Builtin ann Sha256 [e]) x` >>
  drule eval_expr_sha256_cases >> strip_tac >> gvs[bind_def] >>
  Cases_on `builtin_result cx es1.accounts ann Sha256 [expr_type e] [v]` >>
  gvs[]
QED

(* The sha256 continuation reads the outcomes, never the gas observations. *)
Theorem sha256_continuation_gas_obs:
  (case builtin_result cx es1.accounts ann Sha256 tys [v] of
     INR exc => (INR exc, es1)
   | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od) es1) =
    (res, es2) ==>
  !tail. (case builtin_result cx es1.accounts ann Sha256 tys [v] of
     INR exc => (INR exc, es1 with gas_obs := tail)
   | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od)
                (es1 with gas_obs := tail)) =
    (res, es2 with gas_obs := tail)
Proof
  Cases_on `builtin_result cx es1.accounts ann Sha256 tys [v]` >> simp[] >>
  simp[ignore_bind_def, bind_def, sha256_source_outcome_step] >>
  Cases_on `es1.outcomes` >> simp[return_def] >> strip_tac >> gvs[] >>
  rename1 `SOME os` >> Cases_on `os` >> gvs[] >>
  rename1 `SOME (outcome::_)` >>
  Cases_on `call_outcome_success outcome` >> gvs[return_def]
QED

Theorem expr_exit_INR_cast:
  expr_exit (INR exc : value + exception) r ==>
  expr_exit (INR exc : eval_result + exception) r
Proof
  Cases_on `exc` >> Cases_on `r` >> simp[expr_exit_def] >>
  rename1 `Error err` >> Cases_on `err` >> simp[expr_exit_def]
QED

(* Unary composition keeps the complete argument postcondition available to
   the suffix, including the footprint and protected-allocation frame. The
   suffix is an actual counted target path from every operand endpoint. *)
Theorem compile_typed_unary_builtin_vv_sim:
  expr_body_pre cenv cx env (Builtin ann bt [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es /\ expr_type e = BaseT bty /\
  ~precompile_builtin bt /\ bt <> Len /\ ~is_self_codesize bt [e] /\
  builtin_args_length_ok bt 1 /\
  (!sa sb vv. compile_expr cenv ty (Builtin ann bt [e]) sa = (vv,sb) ==>
    ?x sm. lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
      code x sm = (vv,sb)) /\
  (!x. cs_appends (code x)) /\
  (!st0 sa sm sb x vv s0 v gs es' s.
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    code x sm = (vv,sb) /\ fn_has_code sm sb func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    local_ptrs_reserved cenv sm /\
    bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
      (INL v,es') /\
    value_has_type (BaseTV bty) v /\ expr_sim_inv cenv cx env es' /\
    expr_res_ok (builtin_result cx es'.accounts ann bt [expr_type e] [v]) /\
    (!H. valid_horizon cx st0 H es'.storage_trace ==>
       expr_post H ctx func cenv cx e es sa sm s0 es' v x s) /\
    (?H. valid_horizon cx st0 H es'.storage_trace) /\ ~s.vs_halted /\
    s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
    ?n r. gas_marked_path F ctx func s n r /\
      ((?t rv. r = OK t /\
          builtin_result cx es'.accounts ann bt [expr_type e] [v] = INL rv /\
          (!H. valid_horizon cx st0 H es'.storage_trace ==>
             vv_post H ctx func cenv cx (Builtin ann bt [e]) es sa sb s0 es'
               (Value rv) vv t) /\
          t.vs_current_bb = sb.cs_current_bb /\
          t.vs_inst_idx = LENGTH sb.cs_current_insts) \/
       (exit_result r /\
        expr_exit (builtin_result cx es'.accounts ann bt [expr_type e] [v]) r))) ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann bt [e]) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_def] >> rpt strip_tac >>
  `!n. bt <> Slice n` by (rpt strip_tac >> gvs[builtin_args_length_ok_def]) >>
  `expr_body_pre cenv cx env e es` by
    (drule expr_body_pre_builtin_arg >>
     disch_then irule >> gvs[expr_body_pre_def]) >>
  qpat_x_assum `!sa sb vv. _` drule >> strip_tac >>
  `cs_appends (code x)` by simp[] >>
  drule_all hash_unary_suffix_cut >> strip_tac >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[expr_body_pre_gas_admissible] >>
  `eval_expr cx (Builtin ann bt [e]) =
   bind (bind (eval_expr cx e) (read_result cx))
     (\v es. ((case builtin_result cx es.accounts ann bt [expr_type e] [v] of
                 INL w => INL (Value w) | INR exc => INR exc), es))` by
    (irule eval_expr_unary_builtin_action >> simp[]) >>
  qpat_x_assum `gas_admissible (eval_expr _ _) _ _`
    (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
  asm_rewrite_tac[] >> strip_tac >>
  irule expr_sim_suffix >>
  first_assum (irule_at (Pat `expr_sim _ _ _ _ _ _ _`)) >>
  first_assum (irule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
  simp[vyperStorageTraceTheory.storage_trace_frame_def] >> conj_tac
  >- (rpt strip_tac >> fs[halt_exit_def] >> metis_tac[expr_exit_INR_cast]) >>
  rpt strip_tac >>
  drule_at (Pat `bind _ _ _ = _`)
    (CONV_RULE (DEPTH_CONV ETA_CONV) expr_body_pre_base_result) >>
  disch_then (qspecl_then [`env`, `cenv`] mp_tac) >>
  simp[] >> strip_tac >>
  `expr_res_ok (builtin_result cx ee.accounts ann bt [expr_type e] [v])` by
    (qpat_x_assum `!gs res ee. _` (qspec_then `gs` mp_tac) >> simp[bind_def] >>
     Cases_on `builtin_result cx ee.accounts ann bt [expr_type e] [v]` >>
     gvs[expr_vv_res_ok_def, expr_res_ok_def]) >>
  qpat_x_assum `!st0 sa sm sb x vv s0 v gs es' s. _`
    (drule_all o SIMP_RULE bool_ss [PULL_EXISTS]) >> strip_tac >>
  `ee with gas_obs := [] = ee` by
    simp[evaluation_state_component_equality] >>
  `builtin_result cx ee.accounts ann bt [expr_type e] [v] <> INR HaltException` by
    (simp[builtin_result_def] >> CASE_TAC >> simp[]) >>
  qexists_tac `REPLICATE n F` >>
  rewrite_tac[gas_summary_at_def, gas_marked_exec_def] >>
  qexistsl_tac [`case builtin_result cx ee.accounts ann bt [expr_type e] [v] of
                   INL w => INL (Value w) | INR exc => INR exc`, `ee`, `r`] >>
  simp[expr_exit_success_map] >>
  Cases_on `builtin_result cx ee.accounts ann bt [expr_type e] [v]` >>
  gvs[halt_exit_def]
QED

Theorem sha256_continuation_frame:
  storage_trace_frame (\es1.
    case builtin_result cx es1.accounts ann Sha256 [ty] [v] of
      INR exc => (INR exc, es1)
    | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od) es1)
Proof
  `!w. storage_trace_frame
         (do precompile_call_success Sha256 [v]; return (Value w) od)` by
    simp[storage_trace_frame_ignore_bind, storage_trace_frame_return,
         storage_trace_frame_precompile_call_success] >>
  simp[storage_trace_frame_def] >> rpt gen_tac >>
  Cases_on `builtin_result cx st.accounts ann Sha256 [ty] [v]` >> simp[] >>
  qpat_x_assum `!w. storage_trace_frame _` (qspec_then `x` mp_tac) >>
  disch_then (mp_tac o Q.SPECL [`st`, `observations`] o
              PURE_ONCE_REWRITE_RULE [storage_trace_frame_def]) >>
  simp[]
QED

(* The sha256 composition: the operand, then the digest's precompile call,
   whose outcome the source consumes. *)
Theorem compile_typed_sha256_unary_vv_sim:
  expr_body_pre cenv cx env (Builtin ann Sha256 [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es /\ expr_type e = BaseT bty /\
  (!sa sb vv. compile_expr cenv ty (Builtin ann Sha256 [e]) sa = (vv,sb) ==>
    ?x sm. lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
      code x sm = (vv,sb)) /\
  (!x. cs_appends (code x)) /\
  (!st0 sa sm sb x vv s0 v gs es1 s res es2.
    lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
    code x sm = (vv,sb) /\ fn_has_code sm sb func /\
    fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
    local_ptrs_reserved cenv sm /\
    bind (eval_expr cx e) (read_result cx) (es with gas_obs := gs) =
      (INL v,es1) /\
    value_has_type (BaseTV bty) v /\ expr_sim_inv cenv cx env es1 /\
    expr_vv_res_ok res /\
    (case builtin_result cx es1.accounts ann Sha256 [expr_type e] [v] of
       INR exc => (INR exc,es1)
     | INL w => (do precompile_call_success Sha256 [v]; return (Value w) od) es1) =
       (res,es2) /\
    (!H. valid_horizon cx st0 H es1.storage_trace ==>
       expr_post H ctx func cenv cx e es sa sm s0 es1 v x s) /\
    (?H. valid_horizon cx st0 H es1.storage_trace) /\ ~s.vs_halted /\
    s.vs_current_bb = sm.cs_current_bb /\
    s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
    ?n r. gas_marked_path F ctx func s n r /\
      ((?t rv. r = OK t /\ res = INL rv /\
          (!H. valid_horizon cx st0 H es2.storage_trace ==>
             vv_post H ctx func cenv cx (Builtin ann Sha256 [e]) es sa sb s0 es2
               rv vv t) /\
          t.vs_current_bb = sb.cs_current_bb /\
          t.vs_inst_idx = LENGTH sb.cs_current_insts) \/
       (exit_result r /\ expr_exit res r))) ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann Sha256 [e]) es
Proof
  strip_tac >> rewrite_tac[expr_vv_sim_def] >> rpt strip_tac >>
  `expr_body_pre cenv cx env e es` by
    (drule expr_body_pre_builtin_arg >>
     disch_then irule >> gvs[expr_body_pre_def]) >>
  qpat_x_assum `!sa sb vv. _` drule >> strip_tac >>
  `cs_appends (code x)` by simp[] >>
  drule_all hash_unary_suffix_cut >> strip_tac >>
  `gas_admissible (bind (eval_expr cx e) (read_result cx)) expr_res_ok es` by
    metis_tac[expr_body_pre_gas_admissible] >>
  qpat_x_assum `gas_admissible (eval_expr _ _) _ _`
    (mp_tac o REWRITE_RULE [gas_admissible_def]) >>
  rewrite_tac[eval_expr_sha256_action] >> strip_tac >>
  irule expr_sim_suffix >>
  first_assum (irule_at (Pat `expr_sim _ _ _ _ _ _ _`)) >>
  first_assum (irule_at (Pat `lower_value _ _ _ _ _ = _`)) >>
  simp[] >> conj_tac
  >- (rpt strip_tac >> fs[halt_exit_def] >> metis_tac[expr_exit_INR_cast]) >>
  conj_tac >- simp[sha256_continuation_frame] >>
  rpt strip_tac >>
  drule_at (Pat `bind _ _ _ = _`)
    (CONV_RULE (DEPTH_CONV ETA_CONV) expr_body_pre_base_result) >>
  disch_then (qspecl_then [`env`, `cenv`] mp_tac) >>
  simp[] >> strip_tac >>
  Cases_on `case builtin_result cx ee.accounts ann Sha256 [expr_type e] [v] of
              INR exc => (INR exc,ee)
            | INL w => (do precompile_call_success Sha256 [v];
                           return (Value w) od) ee` >>
  rename1 `_ = (res, es2)` >>
  `res <> INR HaltException` by
    (qpat_assum `_ = (res, es2)` mp_tac >>
     simp[builtin_result_def, sha256_source_outcome_step,
          ignore_bind_def, bind_def, return_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
  `expr_vv_res_ok res` by
    (qpat_x_assum `!gs res ee. _` (qspec_then `gs` mp_tac) >> simp[bind_def] >>
     disch_then irule >> gvs[]) >>
  qpat_x_assum `!st0 sa sm sb x vv s0 v gs es1 s res es2. _`
    (drule_all o SIMP_RULE bool_ss [PULL_EXISTS]) >> strip_tac >>
  drule sha256_continuation_gas_obs >> strip_tac >>
  `es2 with gas_obs := [] = es2` by
    (first_x_assum (qspec_then `[]` mp_tac) >>
     `ee with gas_obs := [] = ee` by
       simp[evaluation_state_component_equality] >>
     pop_assum SUBST1_TAC >>
     qpat_x_assum `_ = (res, es2)` SUBST1_TAC >>
     simp[] >> metis_tac[]) >>
  qexists_tac `REPLICATE n F` >>
  rewrite_tac[gas_summary_at_def, gas_marked_exec_def] >>
  qexistsl_tac [`res`, `es2`, `r`] >>
  simp[halt_exit_def] >> metis_tac[]
QED

Theorem hash_eval_operand_inst_idx[simp]:
  eval_operand op (s with vs_inst_idx := n) = eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def, lookup_var_def]
QED

Theorem hash_buffer_suffix_shape:
  (compile_keccak256_bytes x sa = (op,sb) \/
   compile_keccak256_bytesm x m sa = (op,sb) \/
   compile_sha256_bytes x sa = (op,sb) \/
   compile_sha256_bytesm x m sa = (op,sb)) ==>
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb)
Proof
  strip_tac >>
  gvs[compile_keccak256_bytes_def, compile_keccak256_bytesm_def,
      compile_sha256_bytes_def, compile_sha256_bytesm_def,
      contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
      comp_bind_def, comp_ignore_bind_def, comp_return_def, fresh_id_def,
      fresh_var_def, emit_def, same_blocks_def, emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[is_terminator_def, mk_inst_def]
QED

Theorem keccak_suffix_shape:
  (compile_keccak256_bytes x sa = (op,sb) \/
   compile_keccak256_bytesm x m sa = (op,sb)) ==>
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb)
Proof
  strip_tac >> irule hash_buffer_suffix_shape >>
  qexistsl [`m`, `op`, `x`] >> simp[]
QED

Theorem keccak_word_vv_post:
  stmt_state_rel H ctx func cenv cx es' s /\
  storage_well_formed_on cx es' (FST H) /\
  eval_operand op s = SOME (word_of_bytes T (0w:bytes32) (Keccak_256_w64 bs)) /\
  wb_frame cenv es es' sa s0 s /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) bt [e])
    es sa sb s0 es' (Value (BytesV (Keccak_256_w64 bs)))
    (StackValue (BaseT (BytesT (Fixed 32))) op) s
Proof
  strip_tac >> irule vv_post_word_intro >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def, typed_val_to_w256_def,
       PAD_RIGHT, vyperTypeBytesCryptoTheory.LENGTH_Keccak_256_w64,
       word_of_bytes_be_def, expr_has_effect_thm] >>
  first_assum ACCEPT_TAC
QED

Theorem keccak_fixed_post_run:
  expr_post H ctx func cenv cx e es sa sm s0 es' (BytesV bs) x s /\
  expr_type e = BaseT (BytesT (Fixed m)) /\
  value_has_type (BaseTV (BytesT (Fixed m))) (BytesV bs) /\ m <= 32 /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_keccak256_bytesm x m sm = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Keccak256 [e])
      es sa sb s0 es' (Value (BytesV (Keccak_256_w64 bs)))
      (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >> drule_all hash_fixed_post_view >> strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  `MEM (mk_inst sm.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sm.cs_next_var)]) (fn_insts func)` by
    (irule (SRULE [] (Q.INST [`sha` |-> `F`] hash_fixed_alloca_code)) >>
     metis_tac[]) >>
  qpat_x_assum `LENGTH bs = m` (SUBST_ALL_TAC o SYM) >>
  drule_at (Pos hd) compile_keccak256_bytesm_frame >> simp[] >>
  disch_then (drule_at (Pos hd)) >> simp[] >>
  disch_then drule_all >> strip_tac >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> drule_all expr_post_pure_frame >> strip_tac >>
     drule (cj 2 compile_expr_grows) >> strip_tac >>
     match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es'`, `sm`, `s`] >> simp[] >>
     drule expr_post_frame >> simp[wb_frame_def]) >>
  qexists `t` >> simp[] >> irule keccak_word_vv_post >> simp[] >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  irule wb_frame_allocating_tail >> simp[] >>
  qexistsl [`s`, `es'.scopes`, `sm`] >> simp[] >>
  metis_tac[expr_post_frame]
QED

Theorem keccak_memory_post_run:
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_keccak256_bytes x sm = (op,sb) /\
  eval_operand x s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w (LENGTH bs) /\
  mem_bytes_at (b + 32) (LENGTH bs) s.vs_memory = bs /\
  b + 32 < dimword (:256) /\ LENGTH bs < dimword (:256) /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Keccak256 [e])
      es sa sb s0 es' (Value (BytesV (Keccak_256_w64 bs)))
      (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  drule_at (Pos hd) compile_keccak256_bytes_frame >> simp[] >>
  disch_then (drule_at (Pos hd)) >> simp[] >>
  disch_then (drule_at (Pat `mem_bytes_at _ _ _ = _`)) >> simp[] >>
  disch_then drule_all >> strip_tac >>
  `t.vs_memory = s.vs_memory` by
    (qpat_x_assum `_ with vs_vars := _ = _`
      (mp_tac o Q.AP_TERM `\z. z.vs_memory`) >> simp[]) >>
  `t.vs_allocas = s.vs_allocas` by
    (qpat_x_assum `_ with vs_vars := _ = _`
      (mp_tac o Q.AP_TERM `\z. z.vs_allocas`) >> simp[]) >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> irule pure_frame_mem_tail >> qexists_tac `s` >> simp[] >>
     drule_all expr_post_pure_frame >> simp[]) >>
  qexists `t` >> simp[] >> irule keccak_word_vv_post >> simp[] >>
  irule wb_frame_readonly_tail >> qexistsl [`sm`, `s`] >> simp[] >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  metis_tac[expr_post_frame]
QED

Theorem keccak_typed_post_run:
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_keccak256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_keccak256_bytesm x m sm
   | _ => compile_keccak256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    ?r. builtin_result cx es'.accounts (BaseT (BytesT (Fixed 32)))
      Keccak256 [expr_type e] [v] = INL r /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Keccak256 [e])
      es sa sb s0 es' (Value r) (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >> Cases_on `bty` >>
  gvs[is_bytes_or_string_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  gvs[is_bytestring_type_def, builtin_result_def, evaluate_builtin_def, precompile_input_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >>
      gvs[is_bytestring_type_def]
      >- (irule keccak_fixed_post_run >> goal_assum (drule_at Any) >>
          simp[vyperTypingTheory.value_has_type_def] >>
          gvs[vyperValueTheory.evaluate_type_def,
              vyperTypingTheory.value_has_type_def]) >>
      drule_at (Pos hd) hash_dynamic_post_view >> simp[] >> strip_tac >>
      irule keccak_memory_post_run >> goal_assum (drule_at Any) >>
      metis_tac[]) >>
  drule_at (Pos hd) hash_string_post_view >> simp[] >> strip_tac >>
  irule keccak_memory_post_run >> goal_assum (drule_at Any) >>
  simp[] >> qexistsl [`b`, `StringV s'`] >> simp[] >>
  `b < dimword (:256)` by decide_tac >> simp[]
QED

Theorem cs_appends_stack_value:
  cs_appends code ==> cs_appends (\s. as_stack_val ty (code s))
Proof
  simp[cs_appends_def] >> rpt strip_tac >>
  rename1 `as_stack_val ty (code s) = _` >>
  Cases_on `code s` >> gvs[as_stack_val_def] >> metis_tac[]
QED

Theorem keccak_typed_suffix_shape:
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  (if is_bytestring_type (expr_type e) then compile_keccak256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_keccak256_bytesm x m sm
   | _ => compile_keccak256_word x sm) = (op,sb) ==>
  same_blocks sm sb /\
  sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sm sb)
Proof
  strip_tac >> Cases_on `bty` >> gvs[is_bytes_or_string_type_def,
    is_bytestring_type_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >> gvs[is_bytestring_type_def] >>
      irule keccak_suffix_shape >> qexistsl [`n`, `op`, `x`] >> simp[]) >>
  irule keccak_suffix_shape >> qexistsl [`0`, `op`, `x`] >> simp[]
QED

(* Stack-result specialization: discharge type evaluation and turn a checked
   straight-line post-run boundary into the unary continuation interface. *)
Theorem compile_typed_stack_unary_builtin_vv_sim:
  expr_body_pre cenv cx env (Builtin ann bt [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es /\ expr_type e = BaseT bty /\
  ~precompile_builtin bt /\ bt <> Len /\ ~is_self_codesize bt [e] /\
  builtin_args_length_ok bt 1 /\
  (!sa sb vv. compile_expr cenv ty (Builtin ann bt [e]) sa = (vv,sb) ==>
     ?x sm. lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
       as_stack_val ann (code x sm) = (vv,sb)) /\
  (!x. cs_appends (code x)) /\
  (!x sm op sb. code x sm = (op,sb) ==>
     same_blocks sm sb /\
     sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb /\
     EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
       (emitted_insts sm sb)) /\
  (!(H : (bool # bytes32 # type_value) list # num list) sa sm sb x op s0 v es' s.
     lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
     code x sm = (op,sb) /\ fn_has_code sm sb func /\
     fn_inst_ids_distinct func /\ local_ptrs_reserved cenv sa /\
     local_ptrs_reserved cenv sm /\ value_has_type (BaseTV bty) v /\
     evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
     expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
     MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
     ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
       ?r. builtin_result cx es'.accounts ann bt [expr_type e] [v] = INL r /\
       vv_post H ctx func cenv cx (Builtin ann bt [e]) es sa sb s0 es' (Value r)
         (StackValue ann op) t) ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann bt [e]) es
Proof
  strip_tac >> irule compile_typed_unary_builtin_vv_sim >>
  simp[is_self_codesize_def] >>
  qexistsl [`\x sm. as_stack_val ann (code x sm)`, `env`] >> simp[] >>
  conj_tac >- metis_tac[] >>
  reverse conj_tac
  >- (gen_tac >> ho_match_mp_tac cs_appends_stack_value >> simp[SF ETA_ss]) >>
  rpt strip_tac >>
  qpat_x_assum `as_stack_val _ _ = _` mp_tac >>
  Cases_on `code x sm` >> simp[as_stack_val_def] >> strip_tac >> gvs[] >>
  `!n. bt <> Slice n` by (rpt strip_tac >> gvs[builtin_args_length_ok_def]) >>
  `expr_body_pre cenv cx env e es'` by
    (irule expr_body_pre_builtin_arg >>
     first_assum (irule_at (Pat `expr_body_pre _ _ _ _ _`)) >> simp[]) >>
  `evaluate_type (get_tenv cx) (BaseT bty) = SOME (BaseTV bty)` by
    (drule expr_body_pre_type_evaluates >>
     simp[vyperValueTheory.evaluate_type_def] >>
     Cases_on `bty` >> gvs[AllCaseEqs()] >>
     rename1 `expr_type e = BaseT (BytesT bd)` >>
     Cases_on `bd` >> gvs[AllCaseEqs()]) >>
  drule (CONV_RULE (DEPTH_CONV ETA_CONV)
    exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom) >>
  simp[] >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!H sa sm sb x op s0 v es' s. _` (drule_all_then strip_assume_tac) >>
  qpat_x_assum `!x sm op sb. code x sm = (op,sb) ==> _` drule >> strip_tac >>
  qpat_x_assum `same_blocks _ _`
    (strip_assume_tac o REWRITE_RULE [same_blocks_def]) >>
  drule_all hash_run_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  goal_assum drule >> gvs[] >> rpt strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    drule >> strip_tac >>
  qpat_x_assum `!H sa sm sb x op s0 v es' s. _`
    (qspecl_then [`H'`, `sa`, `sm`, `r`, `x`, `q`, `s0`, `v`, `es'`, `s`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  strip_tac >> gvs[]
QED

Theorem compile_keccak256_typed_vv_sim:
  expr_body_pre cenv cx env (Builtin ann Keccak256 [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann Keccak256 [e]) es
Proof
  strip_tac >>
  `is_bytes_or_string_type (expr_type e) /\ ann = BaseT (BytesT (Fixed 32))` by
    (irule (SRULE [] (Q.INST [`b` |-> `Keccak256`,
       `ts` |-> `[expr_type e]`] hash_builtin_types)) >>
     gvs[expr_body_pre_def, well_typed_expr_def]) >>
  `?bty. expr_type e = BaseT bty` by
    (Cases_on `expr_type e` >> gvs[is_bytes_or_string_type_def]) >>
  irule compile_typed_stack_unary_builtin_vv_sim >>
  simp[builtin_args_length_ok_def, is_self_codesize_def] >>
  reverse conj_tac >- (qexists `env` >> gvs[]) >>
  qexists `\x sm.
    (if is_bytestring_type (expr_type e) then compile_keccak256_bytes x sm
     else case expr_type e of
       BaseT (BytesT (Fixed m)) => compile_keccak256_bytesm x m sm
     | _ => compile_keccak256_word x sm)` >> simp[] >>
  rpt conj_tac
  >~ [`vv_post`]
  >- (rpt strip_tac >> drule_at (Pos hd) keccak_typed_post_run >> simp[])
  >~ [`compile_expr cenv ty (Builtin _ _ _) _`]
  >- (rpt strip_tac >>
      qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
      simp[compile_hash_singleton] >> pairarg_tac >> simp[] >> metis_tac[])
  >~ [`same_blocks`]
  >- (rpt gen_tac >> strip_tac >>
      drule_at (Pos hd) keccak_typed_suffix_shape >> simp[] >>
      disch_then drule >> simp[]) >>
  gen_tac >> Cases_on `bty` >> gvs[is_bytes_or_string_type_def,
    is_bytestring_type_def, hash_suffix_appends, SF ETA_ss] >>
  rename1 `expr_type e = BaseT (BytesT bd)` >>
  Cases_on `bd` >> gvs[is_bytestring_type_def, hash_suffix_appends, SF ETA_ss]
QED

Theorem hash_digest_word_vv_post:
  stmt_state_rel H ctx func cenv cx es' s /\
  storage_well_formed_on cx es' (FST H) /\
  eval_operand op s = SOME w /\
  wb_frame cenv es es' sa s0 s /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) bt [e])
    es sa sb s0 es' (Value (BytesV (word_to_bytes w T)))
    (StackValue (BaseT (BytesT (Fixed 32))) op) s
Proof
  strip_tac >> irule vv_post_word_intro >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def, typed_val_to_w256_def,
       PAD_RIGHT, word_of_bytes_be_def, word_of_bytes_word_to_bytes,
       expr_has_effect_thm] >>
  first_assum ACCEPT_TAC
QED

Theorem sha256_fixed_fail_frag:
  compile_sha256_bytesm x len sa = (op,sb) /\
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb) /\
  (!z. x = Var z ==> not_fresh_at sa z) /\ eval_operand x s = SOME w /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst sa.cs_next_id ALLOCA [Lit 32w]
    [STRING #"%" (toString sa.cs_next_var)]) (fn_insts func) /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 1))]) (fn_insts func) ==>
  frag_exec ctx sa sb (\t. t = s) Q
    (expr_exit (INR (Error (RuntimeError "precompile failed"))))
Proof
  strip_tac >> irule hash_abort_frag >> simp[] >>
  drule_all compile_sha256_bytesm_fail >> metis_tac[]
QED

Theorem sha256_memory_fail_frag:
  compile_sha256_bytes x sa = (op,sb) /\
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb) /\
  (!z. x = Var z ==> not_fresh_at sa z) /\
  eval_operand x s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w len /\ b < dimword (:256) /\
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  stmt_state_rel H ctx func cenv cx es s /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\
  MEM (mk_inst (sa.cs_next_id + 2) ALLOCA [Lit 32w]
    [STRING #"%" (toString (sa.cs_next_var + 2))]) (fn_insts func) ==>
  frag_exec ctx sa sb (\t. t = s) Q
    (expr_exit (INR (Error (RuntimeError "precompile failed"))))
Proof
  strip_tac >> irule hash_abort_frag >> simp[] >>
  drule_all compile_sha256_bytes_fail >> metis_tac[]
QED

Theorem sha256_fixed_post_run:
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  expr_post H ctx func cenv cx e es sa sm s0 es' (BytesV bs) x s /\
  expr_type e = BaseT (BytesT (Fixed m)) /\
  value_has_type (BaseTV (BytesT (Fixed m))) (BytesV bs) /\ m <= 32 /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_sha256_bytesm x m sm = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Sha256 [e])
      es sa sb s0 (SND (take_call_outcome NONE 2w bs NONE es'))
      (Value (BytesV (word_to_bytes (SHA_256_bytes bs) T)))
      (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >> drule_all hash_fixed_post_view >> strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  drule_all (SRULE [] (Q.INST [`sha` |-> `T`] hash_fixed_alloca_code)) >>
  strip_tac >>
  qpat_x_assum `LENGTH bs = m` (SUBST_ALL_TAC o SYM) >>
  drule_at (Pos hd) compile_sha256_bytesm_frame >> simp[] >>
  disch_then (drule_at (Pos hd)) >> simp[] >>
  disch_then drule_all >> strip_tac >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> drule_all expr_post_pure_frame >> strip_tac >>
     drule (cj 2 compile_expr_grows) >> strip_tac >>
     match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es'`, `sm`, `s`] >> simp[] >>
     drule expr_post_frame >> simp[wb_frame_def]) >>
  `storage_well_formed_on cx (SND (take_call_outcome NONE 2w bs NONE es')) (FST H)` by
    (`(SND (take_call_outcome NONE 2w bs NONE es')).accounts = es'.accounts /\
      (SND (take_call_outcome NONE 2w bs NONE es')).tStorage = es'.tStorage` by simp[] >>
     metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
  qexists `t` >> simp[] >> irule hash_digest_word_vv_post >> simp[] >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  irule wb_frame_allocating_tail >> simp[] >>
  qexistsl [`s`, `es'.scopes`, `sm`] >> simp[] >>
  `wb_frame cenv es (SND (take_call_outcome NONE 2w bs NONE es')) sa s0 s` by
    (drule expr_post_frame >> simp[wb_frame_def, locals_kept_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem sha256_memory_post_run:
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_sha256_bytes x sm = (op,sb) /\ fn_has_code sm sb func /\
  fn_inst_ids_distinct func /\
  eval_operand x s = SOME (n2w b) /\
  mem_word_at b s.vs_memory = n2w (LENGTH bs) /\
  mem_bytes_at (b + 32) (LENGTH bs) s.vs_memory = bs /\
  b + 32 < dimword (:256) /\ LENGTH bs < dimword (:256) /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Sha256 [e])
      es sa sb s0 (SND (take_call_outcome NONE 2w bs NONE es'))
      (Value (BytesV (word_to_bytes (SHA_256_bytes bs) T)))
      (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  drule_all hash_sha256_memory_alloca_code >> strip_tac >>
  drule_at (Pos hd) compile_sha256_bytes_frame >> simp[] >>
  disch_then (drule_at (Pos hd)) >> simp[] >>
  disch_then (drule_at (Pat `mem_bytes_at _ _ _ = _`)) >> simp[] >>
  disch_then drule_all >> strip_tac >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> drule_all expr_post_pure_frame >> strip_tac >>
     drule (cj 2 compile_expr_grows) >> strip_tac >>
     match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es'`, `sm`, `s`] >> simp[] >>
     drule expr_post_frame >> simp[wb_frame_def]) >>
  `storage_well_formed_on cx (SND (take_call_outcome NONE 2w bs NONE es')) (FST H)` by
    (`(SND (take_call_outcome NONE 2w bs NONE es')).accounts = es'.accounts /\
      (SND (take_call_outcome NONE 2w bs NONE es')).tStorage = es'.tStorage` by simp[] >>
     metis_tac[vyperStorageFootprintTheory.storage_well_formed_on_backends]) >>
  qexists `t` >> simp[] >> irule hash_digest_word_vv_post >> simp[] >>
  drule (cj 2 compile_expr_grows) >> strip_tac >>
  irule wb_frame_allocating_tail >> simp[] >>
  qexistsl [`s`, `es'.scopes`, `sm`] >> simp[] >>
  `wb_frame cenv es (SND (take_call_outcome NONE 2w bs NONE es')) sa s0 s` by
    (drule expr_post_frame >> simp[wb_frame_def, locals_kept_def] >>
     strip_tac >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem sha256_typed_post_run:
  s.vs_outcomes = outcome::rest /\ outcome.co_success /\
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    ?r. builtin_result cx es'.accounts (BaseT (BytesT (Fixed 32)))
      Sha256 [expr_type e] [v] = INL r /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Sha256 [e])
      es sa sb s0 (SND (take_call_outcome NONE 2w (precompile_input Sha256 [v]) NONE es'))
      (Value r) (StackValue (BaseT (BytesT (Fixed 32))) op) t
Proof
  strip_tac >> Cases_on `bty` >>
  gvs[is_bytes_or_string_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def] >>
  gvs[is_bytestring_type_def, builtin_result_def, evaluate_builtin_def, precompile_input_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >>
      gvs[is_bytestring_type_def]
      >- (irule sha256_fixed_post_run >> goal_assum (drule_at Any) >>
          simp[vyperTypingTheory.value_has_type_def] >>
          gvs[vyperValueTheory.evaluate_type_def,
              vyperTypingTheory.value_has_type_def]) >>
      drule_at (Pos hd) hash_dynamic_post_view >> simp[] >> strip_tac >>
      irule sha256_memory_post_run >> goal_assum (drule_at Any) >>
      metis_tac[]) >>
  drule_at (Pos hd) hash_string_post_view >> simp[] >> strip_tac >>
  irule sha256_memory_post_run >> goal_assum (drule_at Any) >>
  simp[] >> qexistsl [`b`, `StringV s'`] >> simp[] >>
  `b < dimword (:256)` by decide_tac >> simp[]
QED

Theorem sha256_typed_suffix_shape:
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) ==>
  same_blocks sm sb /\
  sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sm sb)
Proof
  strip_tac >> Cases_on `bty` >> gvs[is_bytes_or_string_type_def,
    is_bytestring_type_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >> gvs[is_bytestring_type_def] >>
      irule hash_buffer_suffix_shape >> qexistsl [`n`, `op`, `x`] >> simp[]) >>
  irule hash_buffer_suffix_shape >> qexistsl [`0`, `op`, `x`] >> simp[]
QED

Theorem sha256_typed_fail_frag:
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  frag_exec ctx sm sb (\t. t = s) Q
    (expr_exit (INR (Error (RuntimeError "precompile failed"))))
Proof
  strip_tac >>
  drule_all sha256_typed_suffix_shape >> strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  Cases_on `bty` >> gvs[is_bytes_or_string_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >> gvs[is_bytestring_type_def]
      >- (`n <= 32` by gvs[vyperValueTheory.evaluate_type_def] >>
          drule_all hash_fixed_post_view >> strip_tac >>
          drule_all (SRULE [] (Q.INST [`sha` |-> `T`] hash_fixed_alloca_code)) >>
          strip_tac >>
          irule sha256_fixed_fail_frag >> goal_assum (drule_at Any) >>
          simp[] >> metis_tac[]) >>
      drule_at (Pos hd) hash_dynamic_post_view >> simp[] >> strip_tac >>
      drule_all hash_sha256_memory_alloca_code >> strip_tac >>
      `b < dimword (:256)` by decide_tac >>
      irule sha256_memory_fail_frag >> goal_assum (drule_at Any) >>
      simp[] >> metis_tac[]) >>
  gvs[is_bytestring_type_def] >>
  drule_at (Pos hd) hash_string_post_view >> simp[] >> strip_tac >>
  drule_all hash_sha256_memory_alloca_code >> strip_tac >>
  `b < dimword (:256)` by decide_tac >>
  irule sha256_memory_fail_frag >> goal_assum (drule_at Any) >>
  simp[] >> metis_tac[]
QED

Theorem sha256_typed_effectful_suffix:
  expr_post H ctx func cenv cx e es sa sm s0 es1 v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (do precompile_call_success Sha256 [v]; return (Value r) od) es1 = (res,es2) /\
  builtin_result cx es1.accounts (BaseT (BytesT (Fixed 32)))
    Sha256 [expr_type e] [v] = INL r ==>
  frag_exec ctx sm sb (\t. t = s)
    (\t. ?rv. res = INL rv /\
      vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Sha256 [e])
        es sa sb s0 es2 rv (StackValue (BaseT (BytesT (Fixed 32))) op) t)
    (expr_exit res)
Proof
  strip_tac >>
  `es1.outcomes = SOME s.vs_outcomes` by
    (drule expr_post_state >> simp[stmt_state_rel_def, state_rel_def]) >>
  Cases_on `s.vs_outcomes`
  >- (gvs[ignore_bind_def, bind_def, sha256_source_outcome_step] >>
      irule sha256_typed_fail_frag >> simp[] >>
      first_assum (irule_at (Pat `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`)) >>
      simp[]) >>
  rename1 `s.vs_outcomes = outcome::rest` >>
  Cases_on `outcome.co_success` >>
  gvs[ignore_bind_def, bind_def, sha256_source_outcome_step, return_def]
  >- (drule_at (Pat `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`) sha256_typed_post_run >>
      simp[] >> strip_tac >> gvs[] >>
      drule_at (Pos hd) sha256_typed_suffix_shape >> simp[] >> strip_tac >>
      irule hash_run_frag >> simp[] >> metis_tac[]) >>
  irule sha256_typed_fail_frag >> simp[] >>
  first_assum (irule_at (Pat `expr_post H _ _ _ _ _ _ _ _ _ _ _ _ _`)) >> simp[]
QED

Theorem sha256_typed_fail_run:
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t. run_inst_seq (emitted_insts sm sb) s =
    Abort (if s.vs_outcomes = [] then ExHalt_abort else Revert_abort) t
Proof
  strip_tac >>
  `!z. x = Var z ==> not_fresh_at sm z` by
    (drule_at (Pos hd) compile_lower_value_var >> simp[]) >>
  `stmt_state_rel H ctx func cenv cx es' s` by metis_tac[expr_post_state] >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  Cases_on `bty` >> gvs[is_bytes_or_string_type_def] >>
  Cases_on `v` >> gvs[vyperTypingTheory.value_has_type_def]
  >~ [`expr_type e = BaseT (BytesT bd)`]
  >- (Cases_on `bd` >> gvs[is_bytestring_type_def]
      >- (`n <= 32` by gvs[vyperValueTheory.evaluate_type_def] >>
          drule_all hash_fixed_post_view >> strip_tac >>
          drule_all (SRULE [] (Q.INST [`sha` |-> `T`] hash_fixed_alloca_code)) >>
          strip_tac >>
          `~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success)` by
            metis_tac[] >>
          drule_all compile_sha256_bytesm_fail >> simp[]) >>
      drule_at (Pos hd) hash_dynamic_post_view >> simp[] >> strip_tac >>
      drule_all hash_sha256_memory_alloca_code >> strip_tac >>
      `b < dimword (:256)` by decide_tac >>
      `~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success)` by
        metis_tac[] >>
      drule_all compile_sha256_bytes_fail >> simp[]) >>
  gvs[is_bytestring_type_def] >>
  drule_at (Pos hd) hash_string_post_view >> simp[] >> strip_tac >>
  drule_all hash_sha256_memory_alloca_code >> strip_tac >>
  `b < dimword (:256)` by decide_tac >>
  `~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success)` by
    metis_tac[] >>
  drule_all compile_sha256_bytes_fail >> simp[]
QED

Theorem sha256_typed_fail_path:
  ~(?outcome rest. s.vs_outcomes = outcome::rest /\ outcome.co_success) /\
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?n a t. gas_marked_path F ctx func s n (Abort a t)
Proof
  strip_tac >>
  drule_all sha256_typed_fail_run >> strip_tac >>
  drule_all sha256_typed_suffix_shape >> strip_tac >>
  `sb.cs_current_bb = sm.cs_current_bb` by gvs[same_blocks_def] >>
  drule_all hash_abort_path >> metis_tac[]
QED

(* The digest suffix as an actual counted path: its one GAS site, then the
   precompile call whose outcome the source consumes. *)
Theorem sha256_typed_effectful_path:
  (!H. valid_horizon cx st0 H es1.storage_trace ==>
     expr_post H ctx func cenv cx e es sa sm s0 es1 v x s) /\
  valid_horizon cx st0 H es1.storage_trace /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
   else case expr_type e of
     BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
   | _ => compile_sha256_word x sm) = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es1.scopes /\
  (do precompile_call_success Sha256 [v]; return (Value r) od) es1 = (res,es2) /\
  builtin_result cx es1.accounts (BaseT (BytesT (Fixed 32)))
    Sha256 [expr_type e] [v] = INL r /\
  ~s.vs_halted /\ s.vs_current_bb = sm.cs_current_bb /\
  s.vs_inst_idx = LENGTH sm.cs_current_insts ==>
  ?n rr. gas_marked_path F ctx func s n rr /\
    ((?t rv. rr = OK t /\ res = INL rv /\
        (!H. valid_horizon cx st0 H es2.storage_trace ==>
           vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 32))) Sha256 [e])
             es sa sb s0 es2 rv (StackValue (BaseT (BytesT (Fixed 32))) op) t) /\
        t.vs_current_bb = sb.cs_current_bb /\
        t.vs_inst_idx = LENGTH sb.cs_current_insts) \/
     (exit_result rr /\ expr_exit res rr))
Proof
  strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then assume_tac) >>
  `es1.outcomes = SOME s.vs_outcomes` by
    (drule expr_post_state >> simp[stmt_state_rel_def, state_rel_def]) >>
  Cases_on `s.vs_outcomes`
  >- (gvs[ignore_bind_def, bind_def, sha256_source_outcome_step] >>
      qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then assume_tac) >>
      drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) sha256_typed_fail_path >>
      simp[] >> strip_tac >> goal_assum drule >>
      simp[exit_result_def, expr_exit_def]) >>
  rename1 `s.vs_outcomes = outcome::rest` >>
  Cases_on `outcome.co_success` >>
  gvs[ignore_bind_def, bind_def, sha256_source_outcome_step, return_def]
  >- (qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then assume_tac) >>
      drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) sha256_typed_post_run >>
      simp[] >> strip_tac >> gvs[] >>
      drule_at (Pos hd) sha256_typed_suffix_shape >> simp[] >> strip_tac >>
      pop_assum drule >> strip_tac >>
      qpat_x_assum `same_blocks _ _`
        (strip_assume_tac o REWRITE_RULE [same_blocks_def]) >>
      drule_all hash_run_path >>
      disch_then (qspec_then `ctx` strip_assume_tac) >>
      goal_assum drule >> gvs[] >>
      rpt strip_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> _` drule >> strip_tac >>
      drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) sha256_typed_post_run >>
      simp[] >> strip_tac >> gvs[]) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> _` (drule_then assume_tac) >>
  drule_at (Pat `expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`) sha256_typed_fail_path >>
  simp[] >> strip_tac >> goal_assum drule >>
  simp[exit_result_def, expr_exit_def]
QED

Theorem compile_sha256_typed_vv_sim:
  expr_body_pre cenv cx env (Builtin ann Sha256 [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann Sha256 [e]) es
Proof
  strip_tac >>
  `is_bytes_or_string_type (expr_type e) /\ ann = BaseT (BytesT (Fixed 32))` by
    (irule (SRULE [] (Q.INST [`b` |-> `Sha256`,
       `ts` |-> `[expr_type e]`] hash_builtin_types)) >>
     gvs[expr_body_pre_def, well_typed_expr_def]) >>
  `?bty. expr_type e = BaseT bty` by
    (Cases_on `expr_type e` >> gvs[is_bytes_or_string_type_def]) >>
  irule compile_typed_sha256_unary_vv_sim >> simp[] >>
  qexistsl [`\x sm. as_stack_val ann
    (if is_bytestring_type (expr_type e) then compile_sha256_bytes x sm
     else case expr_type e of
       BaseT (BytesT (Fixed m)) => compile_sha256_bytesm x m sm
     | _ => compile_sha256_word x sm)`, `env`] >> simp[] >>
  rpt conj_tac
  >~ [`compile_expr cenv ty (Builtin _ _ _) _`]
  >- (rpt strip_tac >>
      qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
      simp[compile_hash_singleton] >> pairarg_tac >> simp[] >> metis_tac[])
  >~ [`cs_appends`]
  >- (gen_tac >> ho_match_mp_tac cs_appends_stack_value >> simp[SF ETA_ss] >>
      Cases_on `bty` >> gvs[is_bytes_or_string_type_def,
        is_bytestring_type_def, hash_suffix_appends, SF ETA_ss] >>
      rename1 `expr_type e = BaseT (BytesT bd)` >>
      Cases_on `bd` >> gvs[is_bytestring_type_def, hash_suffix_appends, SF ETA_ss])
  >~ [`gas_marked_path`]
  >- (rpt strip_tac >>
  qpat_x_assum `as_stack_val _ _ = _` mp_tac >>
  qmatch_goalsub_abbrev_tac `as_stack_val _ compiled` >>
  Cases_on `compiled` >> simp[as_stack_val_def] >> strip_tac >>
  gvs[markerTheory.Abbrev_def] >>
  `expr_body_pre cenv cx env e es1` by
    (irule expr_body_pre_builtin_arg >>
     first_assum (irule_at (Pat `expr_body_pre _ _ _ _ _`)) >> simp[]) >>
  `evaluate_type (get_tenv cx) (BaseT bty) = SOME (BaseTV bty)` by
    (drule expr_body_pre_type_evaluates >>
     simp[vyperValueTheory.evaluate_type_def] >>
     Cases_on `bty` >> gvs[AllCaseEqs()] >>
     rename1 `expr_type e = BaseT (BytesT bd)` >>
     Cases_on `bd` >> gvs[AllCaseEqs()]) >>
  drule (CONV_RULE (DEPTH_CONV ETA_CONV)
    exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom) >>
  simp[] >> strip_tac >>
  drule_at (Pos hd) sha256_typed_builtin_result >> simp[] >>
  disch_then (qspecl_then [`v`, `cx`, `es1.accounts`] mp_tac) >>
  simp[] >> strip_tac >> gvs[] >>
  irule sha256_typed_effectful_path >> simp[] >>
  metis_tac[]) >>
  gvs[]
QED

(* The selector's word representation is independent of the hash producer. *)
Theorem method_id_fixed_post_run:
  emit_op SHR [Lit 224w; hash] sm = (sel,sn) /\
  emit_op SHL [Lit 224w; sel] sn = (op,sb) /\
  eval_operand hash s = SOME w /\
  stmt_state_rel H ctx func cenv cx es' s /\ local_ptrs_reserved cenv sm /\
  storage_well_formed_on cx es' (FST H) /\
  sa.cs_next_var <= sm.cs_next_var /\ wb_frame cenv es es' sa s0 s /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Fixed 4))) MethodId [e])
      es sa sb s0 es' (Value (BytesV (TAKE 4 (word_to_bytes w T))))
      (StackValue (BaseT (BytesT (Fixed 4))) op) t
Proof
  strip_tac >> drule_all method_id_mask_frame >> strip_tac >>
  `t.vs_memory = s.vs_memory /\ t.vs_allocas = s.vs_allocas` by
    (qpat_x_assum `_ with vs_vars := _ = _`
       (mp_tac o Q.AP_TERM `\z. (z.vs_memory,z.vs_allocas)`) >> simp[]) >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> irule pure_frame_mem_tail >> qexists_tac `s` >> simp[]) >>
  qexists `t` >> simp[] >> irule vv_post_word_intro >>
  simp[vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def, expr_has_effect_thm] >>
  irule wb_frame_readonly_tail >> qexistsl [`sm`, `s`] >> simp[]
QED

Theorem method_id_dynamic_post_run:
  emit_op SHR [Lit 224w; hash] sm = (sel,sn) /\
  emit_op SHL [Lit 224w; sel] sn = (word,sp) /\
  compile_alloc_buffer 64 sp = (buf,sh) /\
  emit_void MSTORE [buf.buf_operand; Lit 4w] sh = ((),st) /\
  emit_op ADD [buf.buf_operand; Lit 32w] st = (data,sd) /\
  emit_void MSTORE [data; word] sd = ((),sb) /\
  eval_operand hash s = SOME w /\
  stmt_state_rel H ctx func cenv cx es' s /\ fn_inst_ids_distinct func /\
  storage_well_formed_on cx es' (FST H) /\
  local_ptrs_reserved cenv sm /\ fn_has_code sm sb func /\
  sa.cs_next_var <= sm.cs_next_var /\ sa.cs_next_id <= sm.cs_next_id /\
  wb_frame cenv es es' sa s0 s /\ local_ptrs_reserved cenv sa /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes /\
  (~expr_has_effect e ==> pure_frame cenv func es sa s0 s) ==>
  ?t. run_inst_seq (emitted_insts sm sb) s = OK t /\
    vv_post H ctx func cenv cx (Builtin (BaseT (BytesT (Dynamic 4))) MethodId [e])
      es sa sb s0 es' (Value (BytesV (TAKE 4 (word_to_bytes w T))))
      (LocatedValue (BaseT (BytesT (Dynamic 4)))
        (mk_ptr buf.buf_operand LocMemory)) t
Proof
  strip_tac >> drule_all hash_method_id_mask_cut >> strip_tac >>
  drule_all method_id_dynamic_suffix_frame >> strip_tac >>
  `sm.cs_next_id <= sp.cs_next_id /\ sp.cs_next_id < sb.cs_next_id` by
    (qpat_x_assum `emit_op SHR _ _ = _` mp_tac >>
     qpat_x_assum `emit_op SHL _ _ = _` mp_tac >>
     qpat_x_assum `compile_alloc_buffer _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [data; word] _ = _` mp_tac >>
     qpat_x_assum `emit_op ADD _ _ = _` mp_tac >>
     qpat_x_assum `emit_void MSTORE [buf.buf_operand; _] _ = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
       comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def] >> rpt strip_tac >> gvs[]) >>
  `~expr_has_effect e ==> pure_frame cenv func es sa s0 t` by
    (strip_tac >> match_mp_tac pure_frame_trans >>
     qexistsl_tac [`es'`, `sm`, `s`] >> fs[wb_frame_def]) >>
  qexists `t` >> simp[] >>
  irule (SRULE [vyperASTTheory.expr_type_def]
    (Q.INST [`e` |-> `Builtin (BaseT (BytesT (Dynamic 4))) MethodId [e]`]
      vv_post_allocated_memory_intro)) >>
  simp[contextTheory.mk_ptr_def, vyperASTTheory.expr_type_def, is_word_type_def,
       vyperValueTheory.evaluate_type_def, expr_has_effect_thm] >>
  conj_tac
  >- (qexistsl [`sp.cs_next_id`, `w2n p`, `64`] >>
      simp[val_wf_def, val_footprint_def, type_slot_size_def,
           vfmConstantsTheory.word_size_def, type_memory_size_def, dimword_def] >>
      rpt strip_tac >>
      qpat_x_assum `!n b sz. local_region _ _ t _ _ _ ==> regions_disjoint _ _ _ _`
        drule >> simp[regions_disjoint_def]) >>
  irule wb_frame_allocating_tail >> simp[] >>
  qexistsl [`s`, `es'.scopes`, `sm`] >> simp[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  rpt strip_tac >>
  qpat_x_assum `!aid off len. _ /\ FLOOKUP s.vs_allocas aid = SOME (off,len) ==> _` irule >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem method_id_of_keccak_result:
  builtin_result cx acc (BaseT (BytesT (Fixed 32))) Keccak256 [ty] [v] = INL r ==>
  ?bs. r = BytesV bs /\ LENGTH bs = 32 /\
    !ann. builtin_result cx acc ann MethodId [ty] [v] =
      INL (BytesV (TAKE 4 bs))
Proof
  Cases_on `v` >>
  simp[builtin_result_def, evaluate_builtin_def,
       vyperTypeBytesCryptoTheory.LENGTH_Keccak_256_w64] >>
  strip_tac >> gvs[] >>
  simp[vyperTypeBytesCryptoTheory.LENGTH_Keccak_256_w64]
QED

Theorem hash_full_bytes_roundtrip:
  LENGTH bs = 32 ==>
  word_to_bytes (typed_val_to_w256 (BaseTV (BytesT (Fixed 32))) (BytesV bs)) T = bs
Proof
  strip_tac >>
  mp_tac (Q.INST [`bd` |-> `Fixed 32`] typed_bytes_prefix) >>
  simp[word_to_bytes_be_def, TAKE_LENGTH_TOO_LONG, LENGTH_word_to_bytes]
QED

Theorem method_id_hash_as_keccak:
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) ==>
  compile_method_id_hash (expr_type e) x sm =
    (if is_bytestring_type (expr_type e) then compile_keccak256_bytes x sm
     else case expr_type e of
       BaseT (BytesT (Fixed m)) => compile_keccak256_bytesm x m sm
     | _ => compile_keccak256_word x sm)
Proof
  strip_tac >> Cases_on `bty` >> gvs[is_bytes_or_string_type_def,
    is_bytestring_type_def, compile_method_id_hash_def] >>
  rename1 `expr_type e = BaseT (BytesT bd)` >> Cases_on `bd` >>
  gvs[is_bytestring_type_def, compile_method_id_hash_def]
QED

(* method_id hashes as keccak256 does; only the use of the word differs. *)
Theorem method_id_hash_typed_post_run:
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_method_id_hash (expr_type e) x sm = (hash,sh) /\
  fn_has_code sm sh func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t bs. run_inst_seq (emitted_insts sm sh) s = OK t /\
    LENGTH bs = 32 /\
    eval_operand hash t = SOME
      (typed_val_to_w256 (BaseTV (BytesT (Fixed 32))) (BytesV bs)) /\
    stmt_state_rel H ctx func cenv cx es' t /\ wb_frame cenv es es' sa s0 t /\
    (~expr_has_effect e ==> pure_frame cenv func es sa s0 t) /\
    !ann. builtin_result cx es'.accounts ann MethodId [expr_type e] [v] =
      INL (BytesV (TAKE 4 bs))
Proof
  strip_tac >>
  `(if is_bytestring_type (expr_type e) then compile_keccak256_bytes x sm
    else case expr_type e of
      BaseT (BytesT (Fixed m)) => compile_keccak256_bytesm x m sm
    | _ => compile_keccak256_word x sm) = (hash,sh)` by
    (drule_all method_id_hash_as_keccak >> disch_then (qspecl_then [`x`, `sm`] mp_tac) >>
     gvs[]) >>
  drule_all keccak_typed_post_run >> strip_tac >>
  drule_all method_id_of_keccak_result >> strip_tac >> gvs[] >>
  qexists `bs` >> simp[] >>
  gvs[vv_post_def, vv_holds_def, expr_val_rel_def,
      vyperASTTheory.expr_type_def, vyperValueTheory.evaluate_type_def,
      wb_frame_def, is_word_type_def, read_result_def, return_def,
      expr_has_effect_thm] >>
  rpt strip_tac >> first_x_assum irule >> simp[] >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  qexists `aid` >> simp[]
QED

Theorem method_id_hash_grows:
  compile_method_id_hash ty x sa = (op,sb) ==>
  sa.cs_next_var <= sb.cs_next_var /\ sa.cs_next_id <= sb.cs_next_id
Proof
  metis_tac[ci_mono_compile_method_id_hash, ci_mono_def, pairTheory.SND]
QED

Theorem method_id_tail_shape:
  compile_method_id_runtime ty x fixed sa = (op,sb) /\
  compile_method_id_hash ty x sa = (hash,sm) ==>
  same_blocks sm sb /\
  sb.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sm sb)
Proof
  simp[compile_method_id_runtime_def, comp_bind_def] >>
  rpt (pairarg_tac >> gvs[]) >> strip_tac >>
  Cases_on `fixed` >>
  gvs[contextTheory.compile_alloc_buffer_def, emit_op_def, emit_void_def,
    comp_bind_def, comp_ignore_bind_def, comp_return_def,
    fresh_id_def, fresh_var_def, emit_def] >>
  gvs[same_blocks_def, emitted_insts_def] >>
  pure_rewrite_tac[GSYM APPEND_ASSOC, DROP_LENGTH_APPEND] >>
  simp[mk_inst_def, is_terminator_def]
QED

Theorem method_id_runtime_typed_post_run:
  expr_post H ctx func cenv cx e es sa sm s0 es' v x s /\
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  evaluate_type (get_tenv cx) (expr_type e) = SOME (BaseTV bty) /\
  value_has_type (BaseTV bty) v /\
  lower_value compile_expr cenv (expr_type e) e sa = (x,sm) /\
  compile_method_id_runtime (expr_type e) x fixed sm = (op,sb) /\
  fn_has_code sm sb func /\ fn_inst_ids_distinct func /\
  local_ptrs_reserved cenv sa /\ local_ptrs_reserved cenv sm /\
  MAP FDOM es.scopes = MAP FDOM es'.scopes ==>
  ?t r. run_inst_seq (emitted_insts sm sb) s = OK t /\
    builtin_result cx es'.accounts
      (BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4)))
      MethodId [expr_type e] [v] = INL r /\
    vv_post H ctx func cenv cx
      (Builtin (BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4))) MethodId [e])
      es sa sb s0 es' (Value r)
      (if fixed then StackValue (BaseT (BytesT (Fixed 4))) op else
       LocatedValue (BaseT (BytesT (Dynamic 4)))
         (mk_ptr op LocMemory)) t
Proof
  strip_tac >> drule_all hash_method_id_runtime_cut >> strip_tac >>
  drule_all hash_method_id_hash_cut >> strip_tac >>
  drule_all method_id_hash_typed_post_run >> strip_tac >>
  rename1 `run_inst_seq (emitted_insts sm sm') s = OK hashed` >>
  `storage_well_formed_on cx es' (FST H)` by fs[expr_post_def] >>
  `sa.cs_next_var <= sm'.cs_next_var /\ sa.cs_next_id <= sm'.cs_next_id` by
    (drule (cj 2 compile_expr_grows) >> strip_tac >>
     drule_all method_id_hash_grows >> strip_tac >> decide_tac) >>
  `local_ptrs_reserved cenv sm'` by
    (irule local_ptrs_reserved_next_var >> qexists `sa` >> simp[]) >>
  `sm'.cs_current_insts = sm.cs_current_insts ++ emitted_insts sm sm' /\
   sb.cs_current_insts = sm'.cs_current_insts ++ emitted_insts sm' sb` by
    (drule_all method_id_tail_shape >> strip_tac >>
     drule_all method_id_hash_as_keccak >>
     disch_then (qspecl_then [`x`, `sm`] SUBST_ALL_TAC) >>
     drule_all keccak_typed_suffix_shape >> simp[]) >>
  Cases_on `fixed` >> gvs[]
  >- suspend "fixed"
  >> suspend "dynamic"
QED

Resume method_id_runtime_typed_post_run[fixed]:
  drule_all method_id_fixed_post_run >> strip_tac >>
  `run_inst_seq (emitted_insts sm sb) s =
     run_inst_seq (emitted_insts sm' sb) hashed` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  qexists `t` >> gvs[hash_full_bytes_roundtrip]
QED

Resume method_id_runtime_typed_post_run[dynamic]:
  drule_all method_id_dynamic_post_run >> strip_tac >>
  `run_inst_seq (emitted_insts sm sb) s =
     run_inst_seq (emitted_insts sm' sb) hashed` by
    (irule (cj 1 run_inst_seq_chain) >> simp[]) >>
  qexists `t` >> gvs[hash_full_bytes_roundtrip]
QED

Finalise method_id_runtime_typed_post_run

Theorem method_id_typed_suffix_shape:
  expr_type e = BaseT bty /\ is_bytes_or_string_type (expr_type e) /\
  compile_method_id_runtime (expr_type e) x fixed sa = (op,sb) ==>
  same_blocks sa sb /\
  sb.cs_current_insts = sa.cs_current_insts ++ emitted_insts sa sb /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode)
    (emitted_insts sa sb)
Proof
  strip_tac >> drule_all hash_method_id_runtime_cut >> strip_tac >>
  drule_all method_id_tail_shape >> strip_tac >>
  drule_all method_id_hash_as_keccak >>
  disch_then (qspecl_then [`x`, `sa`] SUBST_ALL_TAC) >>
  drule_all keccak_typed_suffix_shape >> strip_tac >>
  drule_all emitted_insts_append >> strip_tac >>
  gvs[same_blocks_def]
QED

Theorem vv_post_pointer_cong:
  p.ptr_operand = q.ptr_operand /\ p.ptr_location = q.ptr_location /\
  p.ptr_refs = q.ptr_refs /\
  vv_post H ctx func cenv cx e es sa sb s0 es' r (LocatedValue ty p) t ==>
  vv_post H ctx func cenv cx e es sa sb s0 es' r (LocatedValue ty q) t
Proof
  strip_tac >>
  qpat_x_assum `vv_post H ctx _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  asm_rewrite_tac[vv_post_def, vv_holds_def, vv_at_def, vv_own_def,
                  vv_storage_live_def, vv_place_ptr_def]
QED

Theorem compile_method_id_runtime_typed_vv_sim:
  expr_body_pre cenv cx env (Builtin ann MethodId [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es /\ method_id_literal e = NONE ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann MethodId [e]) es
Proof
  strip_tac >>
  `is_bytes_or_string_type (expr_type e) /\
    (ann <> BaseT (BytesT (Dynamic 4)) ==> ann = BaseT (BytesT (Fixed 4)))` by
    (mp_tac (SRULE [] (Q.INST [`b` |-> `MethodId`,
       `ty` |-> `ann`, `ts` |-> `[expr_type e]`] hash_builtin_types)) >>
     (impl_tac >- gvs[expr_body_pre_def, well_typed_expr_def]) >> metis_tac[]) >>
  `?bty. expr_type e = BaseT bty` by
    (Cases_on `expr_type e` >> gvs[is_bytes_or_string_type_def]) >>
  qabbrev_tac `fixed = (ann = BaseT (BytesT (Fixed 4)))` >>
  `ann = BaseT (BytesT (if fixed then Fixed 4 else Dynamic 4))` by
    (gvs[Abbr `fixed`] >> metis_tac[]) >>
  irule compile_typed_unary_builtin_vv_sim >>
  simp[builtin_args_length_ok_def, is_self_codesize_def] >>
  qexistsl [`\x sm. let (op,sb) =
      compile_method_id_runtime (expr_type e) x fixed sm in
      ((if fixed then StackValue ann op else
        LocatedValue ann (mk_ptr op LocMemory)),sb)`, `env`] >> simp[] >>
  rpt conj_tac
  >~ [`compile_expr cenv ty (Builtin _ _ _) _`] >- suspend "compile"
  >~ [`cs_appends`] >- suspend "appends"
  >~ [`gas_marked_path`] >- suspend "continuation" >>
  gvs[]
QED

Resume compile_method_id_runtime_typed_vv_sim[compile]:
  rpt strip_tac >>
  qpat_x_assum `compile_expr _ _ _ _ = _` mp_tac >>
  simp[compile_method_id_singleton_runtime] >>
  pairarg_tac >> simp[] >>
  Cases_on `compile_method_id_runtime (expr_type e) v fixed sm` >>
  Cases_on `fixed` >> gvs[as_stack_val_def, as_ptr_val_def] >>
  metis_tac[]
QED

Resume compile_method_id_runtime_typed_vv_sim[appends]:
  gen_tac >> simp[cs_appends_def] >> rpt gen_tac >>
  pairarg_tac >> simp[] >> strip_tac >> gvs[] >>
  drule (SRULE [cs_appends_def] (cj 5 hash_suffix_appends)) >> simp[]
QED

Resume compile_method_id_runtime_typed_vv_sim[continuation]:
  rpt strip_tac >> pairarg_tac >> gvs[] >>
  `expr_body_pre cenv cx env e es'` by
    (irule expr_body_pre_builtin_arg >>
     first_assum (irule_at (Pat `expr_body_pre _ _ _ _ _`)) >> simp[]) >>
  `evaluate_type (get_tenv cx) (BaseT bty) = SOME (BaseTV bty)` by
    (drule expr_body_pre_type_evaluates >>
     simp[vyperValueTheory.evaluate_type_def] >>
     Cases_on `bty` >> gvs[AllCaseEqs()] >>
     rename1 `expr_type e = BaseT (BytesT bd)` >>
     Cases_on `bd` >> gvs[AllCaseEqs()]) >>
  drule (CONV_RULE (DEPTH_CONV ETA_CONV)
    exprSimWordArgsTheory.forced_eval_expr_preserves_scopes_dom) >>
  simp[] >> strip_tac >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  drule_at (Pos hd) method_id_runtime_typed_post_run >> simp[] >>
  disch_then drule_all >> strip_tac >>
  drule_at (Pos hd) method_id_typed_suffix_shape >> simp[] >>
  disch_then drule_all >> strip_tac >>
  qpat_x_assum `same_blocks _ _`
    (strip_assume_tac o REWRITE_RULE [same_blocks_def]) >>
  drule_all hash_run_path >>
  disch_then (qspec_then `ctx` strip_assume_tac) >>
  goal_assum drule >> simp[] >> rpt strip_tac >>
  qpat_x_assum `!H. valid_horizon _ _ H _ ==> expr_post _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    drule >> strip_tac >>
  drule_at (Pos hd) method_id_runtime_typed_post_run >> simp[] >>
  disch_then drule_all >> strip_tac >> gvs[] >>
  Cases_on `fixed` >> gvs[contextTheory.mk_ptr_def] >>
  irule vv_post_pointer_cong >> goal_assum (drule_at Any) >> simp[]
QED

Finalise compile_method_id_runtime_typed_vv_sim

Theorem compile_method_id_other_typed_vv_sim:
  expr_body_pre cenv cx env (Builtin ann MethodId [e]) es /\
  expr_sim ctx func cenv cx (expr_type e) e es /\
  ~(ann = BaseT (BytesT (Fixed 4)) /\
    ?la l. e = Literal la l /\ IS_SOME (method_id_literal (Literal la l))) ==>
  expr_vv_sim ctx func cenv cx ty (Builtin ann MethodId [e]) es
Proof
  strip_tac >> Cases_on `method_id_literal e = NONE`
  >- (irule compile_method_id_runtime_typed_vv_sim >> simp[] >>
      qexists `env` >> simp[]) >>
  `is_bytes_or_string_type (expr_type e) /\
    (ann <> BaseT (BytesT (Dynamic 4)) ==> ann = BaseT (BytesT (Fixed 4)))` by
    (mp_tac (SRULE [] (Q.INST [`b` |-> `MethodId`,
       `ty` |-> `ann`, `ts` |-> `[expr_type e]`] hash_builtin_types)) >>
     (impl_tac >- gvs[expr_body_pre_def, well_typed_expr_def]) >> metis_tac[]) >>
  `?la l. e = Literal la l` by
    (Cases_on `e` >> gvs[method_id_literal_def] >>
     rename1 `method_id_literal (Literal la l)` >> Cases_on `l` >>
     gvs[method_id_literal_def]) >> gvs[] >>
  `IS_SOME (method_id_literal (Literal la l))` by
    (Cases_on `method_id_literal (Literal la l)` >> gvs[]) >>
  drule compile_method_id_literal_dynamic_vv_sim >>
  rw[expr_vv_ok_def] >> first_x_assum irule >> qexists `env` >>
  gvs[expr_sim_pre_body, vyperTypeCallGraphTheory.int_calls_expr_def]
QED
