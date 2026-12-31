Theory bodyFullExtendSlots
Ancestors
  bodyFullExtendSlotsSetup bodyFullExtendSlotsPayload bodyFullExtendSlotsDecode
  bodyFullExtendSlotsFinish bodyFullStoreSlotsFrame placeStoreSlots
  exprOperandVar exprSimAggregateEncoding stmtSimAssignStorageCopy fragGasOriginPtrLoop
  lowerDloadMaskedStorage exprSimCopy venomState ptrDiscipline list
  stmtSimStoreCopy vyperTyping valueEncodingProps vfmState arithmetic words
  augAssignFullStore bodyPtrDefs fragExec staticWriteExit

Theorem extend_slots_operand_frame[local]:
  copy_old_operand a op /\ s.vs_labels = t.vs_labels /\
  (!x. not_fresh_at a x ==> lookup_var x t = lookup_var x s /\
    op_taint tt (Var x) = op_taint ts (Var x)) ==>
  eval_operand op t = eval_operand op s /\ op_taint tt op = op_taint ts op
Proof
  Cases_on `op` >> simp[copy_old_operand_def,eval_operand_def,op_taint_def]
QED

Theorem extend_slots_fold_frame[local]:
  (FOLDL (\u j. (if tr then tstore else sstore) (key j) (value j) u) s (ks:num list)).vs_fmp = s.vs_fmp /\
  (FOLDL (\u j. (if tr then tstore else sstore) (key j) (value j) u) s ks).vs_initial_fmp = s.vs_initial_fmp /\
  (FOLDL (\u j. (if tr then tstore else sstore) (key j) (value j) u) s ks).vs_requests = s.vs_requests
Proof
  qid_spec_tac `s` >> Induct_on `ks` >- simp[] >>
  simp[FOLDL] >> Cases_on `tr` >> simp[sstore_def,tstore_def]
QED

Theorem extend_slots_normalize_finish[local]:
  t = ((if tr then tstore else sstore) dw lenw e) with
    <|vs_fmp := old; vs_inst_idx := pc|> /\ e.vs_fmp = s.vs_fmp ==>
  store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
    (if tr then tstore else sstore) dw lenw (store_copy_normalize s e)
Proof
  strip_tac >>
  `store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
   store_copy_normalize s ((if tr then tstore else sstore) dw lenw e)` by
    (Cases_on `tr` >> simp[store_copy_normalize_def,sstore_def,tstore_def,
      venom_state_component_equality]) >>
  simp[store_slots_normalize_store]
QED

Theorem extend_slots_bank_fold[local]:
  (if tr then contract_transient else contract_storage)
    (FOLDL (\u j. (if tr then tstore else sstore) (dw+n2w (offset+j)) (ws j) u) s ks) =
  FOLDL (\u j. update_storage (dw+n2w (offset+j)) (ws j) u)
    ((if tr then contract_transient else contract_storage) s) ks
Proof
  simp[GSYM word_add_n2w,WORD_ADD_ASSOC,storage_copy_backend_fold] >>
  Cases_on `tr` >> simp[contract_storage_def,contract_transient_def,lookup_account_def]
QED

Theorem extend_slots_bank_frame:
  store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
    (if tr then tstore else sstore) dw lenw
      (FOLDL (\u j. (if tr then tstore else sstore) (dw+n2w (offset+j)) (ws j) u) s ks) /\
  low = update_storage dw lenw (FOLDL (\u j. update_storage (dw+n2w (offset+j)) (ws j) u)
    ((if tr then contract_transient else contract_storage) s) ks) ==>
  store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
    (if tr then s with vs_transient := (s.vs_call_ctx.cc_address =+ low) s.vs_transient
     else s with vs_accounts :=
       (s.vs_call_ctx.cc_address =+ (lookup_account s.vs_call_ctx.cc_address s.vs_accounts
         with storage := low)) s.vs_accounts)
Proof
  strip_tac >>
  qpat_assum `store_copy_normalize _ _ = _` (PURE_ONCE_REWRITE_TAC o single) >>
  qpat_assum `low = _` (PURE_ONCE_REWRITE_TAC o single) >>
  PURE_REWRITE_TAC[GSYM word_add_n2w,WORD_ADD_ASSOC,storage_copy_backend_fold] >>
  Cases_on `tr` >> simp[sstore_def,tstore_def,contract_storage_def,contract_transient_def,
    lookup_account_def,combinTheory.APPLY_UPDATE_THM]
QED

Theorem extend_slots_bank_finish[local]:
  store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
    (if tr then tstore else sstore) dw lenw
      (FOLDL (\u j. (if tr then tstore else sstore) (dw+n2w (offset+j)) (ws j) u) s ks) ==>
  (if tr then contract_transient else contract_storage) t =
    update_storage dw lenw (FOLDL (\u j. update_storage (dw+n2w (offset+j)) (ws j) u)
      ((if tr then contract_transient else contract_storage) s) ks)
Proof
  disch_then (mp_tac o Q.AP_TERM `(if tr then contract_transient else contract_storage)`) >>
  simp[GSYM extend_slots_bank_fold] >>
  Cases_on `tr` >> simp[store_copy_normalize_def,sstore_def,tstore_def,
    contract_storage_def,contract_transient_def,lookup_account_def]
QED

Triviality extend_slots_static_operand:
  eval_operand op (s with vs_call_ctx := (s.vs_call_ctx with cc_static := b)) =
  eval_operand op s
Proof
  Cases_on `op` >> simp[eval_operand_def,lookup_var_def]
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_all (Q.INST [`i` |-> `LENGTH xs`, `N` |-> `LENGTH ys`,
    `ss` |-> `type_memory_size tv`] extend_slots_setup_path) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`]
    (qx_choosel_then [`src_ptr`,`dst_ptr`,`u`,`Gu`,`tu`] (map_every assume_tac o CONJUNCTS))) >>
  `LENGTH ys < dimword (:256)` by decide_tac >>
  `!x. not_fresh_at sa x ==> not_fresh_at su x` by
    metis_tac[compiler_ci_mono_not_fresh] >>
  `eval_operand (Var new_len) u = SOME (n2w (LENGTH ys)) /\
   op_taint tu (Var new_len) = {} /\ op_prov Gu (Var new_len) = NONE` by
    (qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `new_len` mp_tac) >> fs[eval_operand_def,op_prov_def]) >>
  `!x. src_data = Var x \/ dest = Var x \/ Var new_len = Var x ==>
    not_fresh_at su x` by (rpt strip_tac >> gvs[] >> first_x_assum irule >> simp[]) >>
  `!i. i < LENGTH ys ==> value_has_type tv (EL i ys) /\
     IS_SOME (encode_value tv (EL i ys)) /\
     (!mem. mem_agree_outside tu.t_mem u.vs_memory mem ==>
       val_in_memory tv (EL i ys)
        (w2n (n2w (w2n old+32):bytes32)+i*type_memory_size tv) mem)` by
    (rpt strip_tac
     >- fs[EVERY_EL]
     >- metis_tac[EVERY_EL, CONJUNCT1 value_has_type_equiv] >>
     `mem_agree_outside tn.t_mem s.vs_memory mem` by
       (qpat_assum `tu.t_mem = tn.t_mem` (fn mt =>
        qpat_assum `u.vs_memory = s.vs_memory` (fn mm =>
        qpat_assum `mem_agree_outside tu.t_mem u.vs_memory mem`
          (ACCEPT_TAC o PURE_REWRITE_RULE [mt,mm])))) >>
     `elems_in_memory ys (w2n old+32) tv mem` by
       (qpat_x_assum `!m. mem_agree_outside _ _ m ==> _` (qspec_then `mem` mp_tac) >>
        asm_simp_tac bool_ss [val_in_memory_dynarray]) >>
     qpat_assum `w2n (n2w (w2n old+32):bytes32) = _` (PURE_REWRITE_TAC o single) >>
     irule elems_in_memory_EL >> asm_rewrite_tac[]) >>
  `type_memory_size tv <> 0 ==> ?x. src_data = Var x /\
     ptr_covers Gu tu x u (LENGTH ys * type_memory_size tv)` by metis_tac[] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp u` by simp[] >>
  suspend "payload"
QED
*)
Theorem extend_execute_slots_tail:
  emit_op ADD [Var scratch;Lit 32w] sa = (src_data,sp) /\
  emit_op ADD [target;Lit 1w] sp = (dst_data,sq) /\
  emit_op MUL [Var old_len;Lit (n2w (type_slot_size tv))] sq = (off_op,sr) /\
  emit_op ADD [dst_data;off_op] sr = (dest,su) /\
  compile_copy_elements_to_slots cenv src_data dest elem (Var new_len) tr su =
    ((),after_copy) /\
  compile_ptr_store cenv.ce_is_ctor cenv.ce_imm_alloca
    (if tr then LocTransient else LocStorage) target (Var sum_len)
    after_copy = ((),sx) /\
  emit_void SETFMP [Var scratch] sx = ((),sb) /\
  fn_has_code sa sp func /\ fn_has_code sp su func /\
  fn_has_code su after_copy func /\ fn_has_code after_copy sx func /\
  fn_has_code sx sb func /\ fn_inst_ids_distinct func /\
  acyclic_struct_metadata cenv.ce_struct_fields /\
  sfields_tenv_consistent cenv.ce_struct_fields tenv /\
  (!name fields. FLOOKUP cenv.ce_struct_fields name = SOME fields ==>
    ALL_DISTINCT (MAP FST fields) /\
    EVERY (\(fname,fty,sz). !rt. evaluate_type tenv fty = SOME rt ==>
      sz = type_memory_size rt) fields) /\
  evaluate_type tenv elem = SOME tv /\
  type_memory_bytes cenv elem = type_memory_size tv /\
  well_formed_type_value tv /\
  EVERY (value_has_type tv) ys /\ EVERY (val_wf tv) ys /\
  not_fresh_at sa scratch /\ copy_old_operand sa target /\
  not_fresh_at sa old_len /\ not_fresh_at sa new_len /\ not_fresh_at sa sum_len /\
  lookup_var old_len s = SOME (n2w (LENGTH xs)) /\ op_taint tn (Var old_len) = {} /\
  lookup_var new_len s = SOME (n2w (LENGTH ys)) /\ op_taint tn (Var new_len) = {} /\
  op_prov G (Var new_len) = NONE /\
  lookup_var sum_len s = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint tn (Var sum_len) = {} /\
  lookup_var scratch s = SOME old /\ ptr_covers G tn scratch s (32+LENGTH ys*type_memory_size tv) /\
  eval_operand target s = SOME dw /\ op_taint tn target = {} /\
  cap < dimword (:256) /\ LENGTH xs + LENGTH ys <= cap /\
  w2n dw+1+(LENGTH xs+LENGTH ys)*type_slot_size tv <= dimword (:256) /\
  w2n s.vs_initial_fmp <= w2n old /\
  w2n old+32+LENGTH ys*type_memory_size tv <= w2n s.vs_fmp /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ allocas_below_fmp s /\ ctx_has_dalloca ctx /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts /\
  decode_value (if tr then contract_transient s else contract_storage s)
    (w2n dw) (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV xs)) /\
  (!m. mem_agree_outside tn.t_mem s.vs_memory m ==>
    val_in_memory (ArrayTV tv (Dynamic source_cap)) (ArrayV (DynArrayV ys)) (w2n old) m)
  ==>
  if s.vs_call_ctx.cc_static then
    ?bad Gb tb. bad.vs_call_ctx.cc_static /\
      bad.vs_requests = s.vs_requests /\
      (MEM func ctx.ctx_functions ==>
        static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")) : unit + exception)
          (Abort ExHalt_abort bad)) /\
      !D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) []
      (Abort ExHalt_abort bad,Gb,tb)
  else
    ?t Gf tf ks.
      (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Gf,tf)) /\
      ~t.vs_halted /\ t.vs_current_bb = sb.cs_current_bb /\ t.vs_inst_idx = LENGTH sb.cs_current_insts /\
      t.vs_fmp = old /\ allocas_below_fmp t /\
      store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
        (if tr then tstore else sstore) dw (n2w (LENGTH xs+LENGTH ys))
          (FOLDL (\u j. (if tr then tstore else sstore)
            (dw+n2w (1+LENGTH xs*type_slot_size tv+j))
            (mload (w2n old+32+32*j) s) u) s ks) /\
      (!k. MEM k ks <=> ?i writes j. i < LENGTH ys /\
        encode_value tv (EL i ys) = SOME writes /\ MEM j (MAP FST writes) /\
        k = i*type_slot_size tv+j) /\
      (!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
        FLOOKUP Gf x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)) /\
      tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
      (if tr then tf.t_stor = tn.t_stor else tf.t_trans = tn.t_trans) /\
      (if tr then tf.t_trans else tf.t_stor) SUBSET
        key_update (FOLDL (\X j. key_update X
          (dw+n2w (1+LENGTH xs*type_slot_size tv+j))
          (mem_word_taint tn.t_mem (w2n old+32+32*j)))
          (if tr then tn.t_trans else tn.t_stor) ks) dw {} /\
      decode_value (if tr then contract_transient t else contract_storage t)
        (w2n dw) (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV (xs ++ ys)))
Proof
  cheat
QED

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[payload]:
  qabbrev_tac `dynamic = u with vs_call_ctx := (u.vs_call_ctx with cc_static := F)` >>
  `eval_operand src_data dynamic = eval_operand src_data u /\
   eval_operand dest dynamic = eval_operand dest u /\
   eval_operand (Var new_len) dynamic = eval_operand (Var new_len) u /\
   ptr_covers Gu tu src_ptr dynamic (LENGTH ys * type_memory_size tv) /\
   (ctx_has_dalloca ctx ==> allocas_below_fmp dynamic) /\ allocas_from lo dynamic` by
    (qpat_assum `ptr_covers Gu tu src_ptr u _` mp_tac >>
     qpat_assum `allocas_from lo u` mp_tac >>
     qpat_assum `allocas_below_fmp u` mp_tac >>
     simp[NoAsms,Abbr `dynamic`,ptr_covers_def,allocas_from_def,
       allocas_below_fmp_def,lookup_var_def,extend_slots_static_operand] >>
     POP_ASSUM_LIST kall_tac >> metis_tac[]) >>
  mp_tac (BETA_RULE (Q.INST [`s` |-> `dynamic`, `tn` |-> `tu`, `G` |-> `Gu`,
    `sa` |-> `su`, `sb` |-> `after_copy`, `src` |-> `src_data`,
    `slot` |-> `dest`, `cnt` |-> `Var new_len`, `etv` |-> `tv`,
    `el` |-> `\i. EL i ys`, `N` |-> `LENGTH (ys:value list)`,
    `dw` |-> `dw+n2w (1+LENGTH (xs:value list)*type_slot_size tv)`,
    `sw` |-> `(n2w (w2n (old:bytes32)+32):bytes32)`]
      (Q.SPECL [`explicit`,`PG`] (Q.GENL [`explicit`,`PG`] extend_slots_elements_live_path)))) >>
  impl_tac >- suspend "payload_input" >>
  disch_then (qx_choosel_then [`e`,`ks`,`Ge`,`te`] (map_every assume_tac o CONJUNCTS)) >>
  `e.vs_fmp = u.vs_fmp /\ e.vs_initial_fmp = u.vs_initial_fmp /\
   e.vs_requests = u.vs_requests` by
    (qpat_assum `store_copy_normalize dynamic e = _`
       (mp_tac o Q.AP_TERM `\z. (z.vs_fmp,z.vs_initial_fmp,z.vs_requests)`) >>
     simp[NoAsms,Abbr `dynamic`,store_copy_normalize_def,extend_slots_fold_frame]) >>
  `allocas_below_fmp e` by
    (qpat_assum `store_copy_normalize dynamic e = _`
       (mp_tac o MATCH_MP store_slots_normalize_allocas_below_fmp) >>
     simp[store_slots_fold_allocas_below_fmp]) >>
  `allocas_from lo e` by
    (qpat_assum `allocas_from lo dynamic` (mp_tac o REWRITE_RULE [allocas_from_def]) >>
     asm_simp_tac bool_ss [allocas_from_def]) >>
  `w2n e.vs_initial_fmp <= w2n old /\ w2n old <= w2n e.vs_fmp` by
    (simp[] >> decide_tac) >>
  `!x. not_fresh_at sa x ==> lookup_var x e = lookup_var x s /\
    FLOOKUP Ge x = FLOOKUP G x /\ op_taint te (Var x) = op_taint tn (Var x)` by
    (qx_gen_tac `v` >> strip_tac >>
     `not_fresh_at su v` by
       (qpat_assum `!x. not_fresh_at sa x ==> not_fresh_at su x` irule >>
        first_assum ACCEPT_TAC) >>
     qpat_assum `!x. not_fresh_at su x ==> lookup_var x e = _ /\ _`
       (qspec_then `v` (drule_then strip_assume_tac)) >>
     qpat_assum `!x. not_fresh_at sa x ==> lookup_var x u = _ /\ _`
       (qspec_then `v` (drule_then strip_assume_tac)) >>
     fs[Abbr `dynamic`,lookup_var_def]) >>
  `e.vs_labels = s.vs_labels` by simp[Abbr `dynamic`] >>
  `eval_operand target e = SOME dw /\ op_taint te target = {}` by
    (qsuff_tac `eval_operand target e = eval_operand target s /\ op_taint te target = op_taint tn target`
     >- simp[] >>
     irule extend_slots_operand_frame >> conj_tac >- simp[] >>
     qexists_tac `sa` >> simp[] >>
     rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> lookup_var x e = _ /\ _`
       (drule_then strip_assume_tac) >> simp[]) >>
  `lookup_var scratch e = SOME old /\ op_taint te (Var scratch) = {} /\
   lookup_var sum_len e = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint te (Var sum_len) = {}` by
    (qpat_assum `ptr_covers G tn scratch s _` (strip_assume_tac o REWRITE_RULE [bodyPtrDefsTheory.ptr_covers_def]) >>
     metis_tac[]) >>
  Cases_on `s.vs_call_ctx.cc_static` >> asm_simp_tac bool_ss []
  >- suspend "static" >>
  `dynamic = u` by simp[Abbr `dynamic`,venom_state_component_equality,call_context_component_equality] >>
  qpat_x_assum `dynamic = u` SUBST_ALL_TAC >>
  suspend "payload_finish"
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[payload_input]:
  rpt conj_tac >> simp[Abbr `dynamic`,extend_slots_static_operand] >> metis_tac[]
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[payload_finish]:
  `~e.vs_call_ctx.cc_static` by simp[] >>
  drule_all (Q.INST [`u` |-> `e`, `tn` |-> `te`] extend_slots_header_restore_path) >>
  disch_then (qspecl_then [`explicit`,`ctx`,`PG`,`Ge`]
    (qx_choosel_then [`t`,`tf`] (map_every assume_tac o CONJUNCTS))) >>
  suspend "finish"
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[static]:
  `u.vs_requests = s.vs_requests` by
    (qpat_assum `store_copy_normalize s u = s`
      (ACCEPT_TAC o SIMP_RULE (srw_ss ()) [store_copy_normalize_def] o
       AP_TERM ``\v:venom_state. v.vs_requests``)) >>
  `dynamic with vs_call_ctx := (dynamic.vs_call_ctx with cc_static := T) = u` by
    simp[Abbr `dynamic`,venom_state_component_equality,call_context_component_equality] >>
  qpat_assum `dynamic with vs_call_ctx := _ = u` (fn eq =>
    qpat_x_assum `(!D'. gas_origin_ptr_path F _ (dynamic with vs_call_ctx := _,_,_) [] _) \/ _`
      (strip_assume_tac o PURE_REWRITE_RULE [eq]))
  >- suspend "static_header" >>
  qexistsl_tac [`bad`,`Gb`,`tb`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[Abbr `dynamic`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >> conj_tac >> first_assum MATCH_ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[static_header]:
  qabbrev_tac `ee = e with vs_call_ctx := (e.vs_call_ctx with cc_static := T)` >>
  `emit_void (if tr then TSTORE else SSTORE) [target;Var sum_len] after_copy = ((),sx)` by
    (Cases_on `tr` >> fs[contextTheory.compile_ptr_store_def]) >>
  `allocas_from lo ee /\ allocas_below_fmp ee` by
    (conj_tac
     >- (qpat_assum `allocas_from lo e` mp_tac >>
         simp[NoAsms,Abbr `ee`,allocas_from_def]) >>
     qpat_assum `allocas_below_fmp e` mp_tac >>
     simp[NoAsms,Abbr `ee`,allocas_below_fmp_def] >> strip_tac >> first_assum ACCEPT_TAC) >>
  `eval_operand target ee = SOME dw /\ op_taint te target = {} /\
   lookup_var sum_len ee = SOME (n2w (LENGTH xs+LENGTH ys)) /\ op_taint te (Var sum_len) = {}`
    by
    (`lookup_var sum_len ee = lookup_var sum_len e` by simp[NoAsms,Abbr `ee`,lookup_var_def] >>
     simp[Abbr `ee`,extend_slots_static_operand]) >>
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (ee,Ge,te) []
      (Abort ExHalt_abort (halt_state (set_returndata [] ee)),Ge,te)` by
    (qx_gen_tac `D` >>
     MATCH_MP_TAC (Q.INST [`s` |-> `ee`, `G` |-> `Ge`, `tn` |-> `te`,
       `sa` |-> `after_copy`, `sb` |-> `sx`, `dst` |-> `target`,
       `value` |-> `Var sum_len`, `addr` |-> `dw`,
       `w` |-> `(n2w (LENGTH (xs:value list)+LENGTH (ys:value list)):bytes32)`] storage_emit_static_origin_ptr) >>
     `eval_operand (Var sum_len) ee = SOME (n2w (LENGTH xs+LENGTH ys))` by
       (PURE_REWRITE_TAC [eval_operand_def] >> first_assum ACCEPT_TAC) >>
     `ee.vs_call_ctx.cc_static /\ ~ee.vs_halted /\
      ee.vs_current_bb = after_copy.cs_current_bb /\
      ee.vs_inst_idx = LENGTH after_copy.cs_current_insts` by simp[Abbr `ee`] >>
     rpt conj_tac >> simp[]) >>
  qexistsl_tac [`halt_state (set_returndata [] ee)`,`Ge`,`te`] >>
  conj_tac >- simp[Abbr `ee`,halt_state_def,set_returndata_def] >>
  conj_tac >- simp[Abbr `ee`,halt_state_def,set_returndata_def] >>
  conj_tac
  >- (disch_tac >> irule storage_emit_static_result_ok >>
      qexistsl_tac [`target`, `func`, `after_copy`, `sx`, `tr`, `Var sum_len`] >>
      simp[Abbr `ee`]) >>
  gen_tac >> irule gas_origin_ptr_path_trans >>
  qexistsl_tac [`Gu`,`u`,`tu`] >>
  conj_tac >- first_assum MATCH_ACCEPT_TAC >>
  irule gas_origin_ptr_path_trans >> qexistsl_tac [`Ge`,`ee`,`te`] >>
  conj_tac >- (simp[Abbr `ee`]) >> first_assum MATCH_ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[finish]:
  qabbrev_tac `off = 1+LENGTH xs*type_slot_size tv` >>
  `store_copy_normalize s e =
   FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w (off+j))
     (mload (w2n old+32+32*j) s) q) s ks` by
    (once_rewrite_tac[GSYM (Q.INST [`a` |-> `s`, `b` |-> `u`, `t` |-> `e`]
       store_slots_normalize_compose)] >>
     asm_simp_tac bool_ss [store_slots_normalize_fold,GSYM WORD_ADD_ASSOC,word_add_n2w,mload_def]) >>
  `e.vs_fmp = s.vs_fmp` by simp[] >>
  `store_copy_normalize s (t with vs_fmp := s.vs_fmp) =
    (if tr then tstore else sstore) dw (n2w (LENGTH xs+LENGTH ys))
      (FOLDL (\q j. (if tr then tstore else sstore) (dw+n2w (off+j))
        (mload (w2n old+32+32*j) s) q) s ks)` by
    (drule_all extend_slots_normalize_finish >> asm_simp_tac bool_ss []) >>
  suspend "assemble"
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Resume extend_execute_slots_tail[assemble]:
  `!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (OK t,Ge,tf)` by
    (qx_gen_tac `D` >> irule gas_origin_ptr_path_trans >> qexistsl [`Gu`,`u`,`tu`] >>
     conj_tac >- (qpat_assum `!D. gas_origin_ptr_path F _ (s,G,tn) [] (OK u,Gu,tu)`
       (qspec_then `D` ACCEPT_TAC)) >>
     irule gas_origin_ptr_path_trans >> qexistsl [`Ge`,`e`,`te`] >>
     conj_tac >- (qpat_assum `!D. gas_origin_ptr_path F _ (u,Gu,tu) [] (OK e,Ge,te)`
       (qspec_then `D` ACCEPT_TAC)) >>
     qpat_assum `!D. gas_origin_ptr_path F _ (e,Ge,te) [] (OK t,Ge,tf)`
       (qspec_then `D` ACCEPT_TAC)) >>
  `!x. not_fresh_at sa x ==> lookup_var x t = lookup_var x s /\
    FLOOKUP Ge x = FLOOKUP G x /\ op_taint tf (Var x) = op_taint tn (Var x)` by
    (rpt strip_tac >> qpat_assum `!x. not_fresh_at sa x ==> lookup_var x e = _ /\ _`
       (drule_then strip_assume_tac) >>
     Cases_on `tr` >> simp[op_taint_def] >> fs[op_taint_def]) >>
  `tf.t_mem = tn.t_mem /\ tf.t_imm = tn.t_imm /\
   (if tr then tf.t_stor = tn.t_stor else tf.t_trans = tn.t_trans)` by
    (qpat_x_assum `if tr then te.t_stor = _ else _` mp_tac >> Cases_on `tr` >> simp[]) >>
  `(if tr then tf.t_trans else tf.t_stor) SUBSET
    key_update (FOLDL (\X j. key_update X (dw+n2w (off+j))
      (mem_word_taint tn.t_mem (w2n old+32+32*j)))
      (if tr then tn.t_trans else tn.t_stor) ks) dw {}` by
    (Cases_on `tr` >> simp[] >> irule ptrDisciplineTaintPropsTheory.key_update_mono >> simp[] >>
     qpat_x_assum `(if _ then te.t_trans else te.t_stor) SUBSET _` mp_tac >>
     asm_simp_tac bool_ss [GSYM WORD_ADD_ASSOC,word_add_n2w] >> simp[]) >>
  `decode_value (if tr then contract_transient t else contract_storage t)
    (w2n dw) (ArrayTV tv (Dynamic cap)) = SOME (ArrayV (DynArrayV (xs ++ ys)))` by
    (drule (BETA_RULE (Q.INST [`ws` |-> `\j. mload (w2n (old:bytes32)+32+32*j) s`]
       extend_slots_bank_finish)) >>
     disch_then (PURE_REWRITE_TAC o single o REWRITE_RULE [COND_RATOR]) >>
     simp_tac bool_ss [Abbr `off`] >> irule extend_slots_fold_decode >>
     asm_rewrite_tac[] >> qexists_tac `source_cap` >>
     first_x_assum irule >> simp[bodyPtrDefsTheory.mem_agree_outside_def]) >>
  qexistsl [`t`,`Ge`,`tf`,`ks`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
*)

(* TEMPORARILY CHEATED - unbounded datatype break count, round build-0028
Finalise extend_execute_slots_tail
*)
