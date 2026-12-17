(* TOP-LEVEL: structural certificates for the actual LOG compiler and helpers.
   Arguments are compiled in source order and retain their source layout types.
   These certificates do not assume expression execution or payload framing. *)
Theory eventLoweringStructure
Ancestors
  stmtLowering exprLowering exprLoweringProps compileEnv context fragExec list rich_list
Libs pairLib

Theorem compile_log_save_arg_identity:
  !cenv src_ty op args cs.
    is_word_type src_ty \/ ~exprs_can_mutate cenv args ==>
    compile_log_save_arg cenv src_ty op args cs = (op,cs)
Proof
  simp[compile_log_save_arg_def, comp_return_def]
QED

Theorem compile_log_save_arg_ci_mono:
  !cenv src_ty op args cs.
    ci_mono cs (SND (compile_log_save_arg cenv src_ty op args cs))
Proof
  rpt gen_tac >> simp[compile_log_save_arg_def] >>
  IF_CASES_TAC >> simp[ci_mono_comp_return, ci_mono_compile_materialize_vv]
QED

Theorem compile_log_eval_all_ci_mono:
  !cenv args cs.
    ci_mono cs (SND (compile_log_eval_all cenv args cs))
Proof
  Induct_on `args` >> rpt gen_tac >>
  simp_tac (srw_ss()) [Once compile_log_eval_all_def, LET_THM,
    ci_mono_comp_return] >>
  ho_match_mp_tac ci_mono_bind >> conj_tac
  >- simp[ci_mono_lower_value_compile_expr] >>
  rpt gen_tac >> ho_match_mp_tac ci_mono_bind >>
  conj_tac >- simp[compile_log_save_arg_ci_mono] >>
  rpt gen_tac >> ho_match_mp_tac ci_mono_bind >>
  simp[ci_mono_comp_return]
QED

Theorem compile_log_eval_all_types:
  !cenv args cs.
    MAP SND (FST (compile_log_eval_all cenv args cs)) =
    MAP (lowered_value_type cenv) args
Proof
  Induct_on `args` >>
  simp[compile_log_eval_all_def, comp_bind_def, comp_return_def,
    LET_THM, pairTheory.UNCURRY]
QED

Theorem compile_log_eval_all_length:
  !cenv args cs.
    LENGTH (FST (compile_log_eval_all cenv args cs)) = LENGTH args
Proof
  rpt gen_tac >>
  mp_tac (Q.SPECL [`cenv`, `args`, `cs`] compile_log_eval_all_types) >>
  disch_then (mp_tac o AP_TERM ``LENGTH : type list -> num``) >> simp[]
QED

(* A suffix that cannot mutate memory cannot introduce additional snapshots into the prefix. *)
Theorem compile_log_eval_all_append:
  !cenv prefix suffix cs.
    ~exprs_can_mutate cenv suffix ==>
    compile_log_eval_all cenv (prefix ++ suffix) cs =
    (let (left,mid) = compile_log_eval_all cenv prefix cs in
     let (right,final) = compile_log_eval_all cenv suffix mid in
     (left ++ right,final))
Proof
  Induct_on `prefix` >> rpt strip_tac >>
  simp[compile_log_eval_all_def, comp_bind_def, comp_return_def,
    compile_log_save_arg_def, exprs_can_mutate_append, LET_THM,
    pairTheory.UNCURRY]
QED

Theorem compile_log_eval_all_extends_insts:
  !cenv args cs ops cs'.
    compile_log_eval_all cenv args cs = (ops,cs') /\ same_blocks cs cs' ==>
    cs'.cs_current_insts = cs.cs_current_insts ++ emitted_insts cs cs'
Proof
  rpt strip_tac >>
  `ci_mono cs cs'` by
    (mp_tac (Q.SPECL [`cenv`, `args`, `cs`] compile_log_eval_all_ci_mono) >>
     simp[]) >>
  `isPREFIX cs.cs_current_insts cs'.cs_current_insts` by
    gvs[ci_mono_def, same_blocks_def, cs_extends_def, APPEND_EQ_SELF] >>
  gvs[GSYM prefix_drop_equiv, emitted_insts_def]
QED

(* Monotonicity composes through each compiler bind; the operation lemmas
   also cover copies and ABI encoders that create additional blocks. *)
val log_structure_rules =
  [ci_mono_comp_return, ci_mono_emit_op, ci_mono_emit_void, ci_mono_emit_inst,
   ci_mono_compile_alloc_buffer, ci_mono_compile_store_memory,
   ci_mono_compile_abi_encode, compile_log_eval_all_ci_mono];

fun log_structure_tac rules =
  rpt (FIRST
    [CHANGED_TAC (asm_simp_tac (srw_ss()) rules),
     ho_match_mp_tac ci_mono_bind >> conj_tac >> rpt gen_tac,
     ho_match_mp_tac ci_mono_ignore_bind >> conj_tac >> rpt gen_tac,
     IF_CASES_TAC]);

Theorem compile_encode_log_topic_ci_mono:
  !op is_bytes cs.
    ci_mono cs (SND (compile_encode_log_topic op is_bytes cs))
Proof
  rpt gen_tac >> simp_tac (srw_ss()) [compile_encode_log_topic_def] >>
  log_structure_tac log_structure_rules
QED

Theorem compile_log_topic_ops_ci_mono:
  !topics cs. ci_mono cs (SND (compile_log_topic_ops topics cs))
Proof
  Induct_on `topics` >> rpt gen_tac >>
  simp_tac (srw_ss()) [Once compile_log_topic_ops_def] >>
  log_structure_tac (compile_encode_log_topic_ci_mono :: log_structure_rules)
QED

Theorem compile_log_saved_topics_ci_mono:
  !topics cenv cs. ci_mono cs (SND (compile_log_saved_topics cenv topics cs))
Proof
  Induct >> rpt gen_tac >> TRY (PairCases_on `h`) >>
  simp_tac (srw_ss()) [Once compile_log_saved_topics_def] >>
  log_structure_tac (ci_mono_unwrap_value ::
    compile_encode_log_topic_ci_mono :: log_structure_rules)
QED

Theorem compile_log_saved_topics_cons:
  compile_log_saved_topics cenv (row::rows) sa = (ops,sb) <=>
  ?op sm rest.
    compile_log_saved_topics cenv [row] sa = ([op],sm) /\
    compile_log_saved_topics cenv rows sm = (rest,sb) /\ ops = op::rest
Proof
  PairCases_on `row` >>
  simp[compile_log_saved_topics_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem compile_log_saved_topic_cut:
  compile_log_saved_topics cenv [(saved,flag)] sa = ([op],sb) <=>
  ?src su. unwrap_value cenv saved sa = (src,su) /\
    compile_encode_log_topic src flag su = (op,sb)
Proof
  simp[compile_log_saved_topics_def, comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> gvs[]) >> metis_tac[]
QED

Theorem compile_log_store_data_ci_mono:
  !cenv ops types buf offset cs.
    ci_mono cs (SND (compile_log_store_data cenv ops types buf offset cs))
Proof
  Induct_on `ops` >> Cases_on `types` >> rpt gen_tac >>
  simp_tac (srw_ss()) [Once compile_log_store_data_def, LET_THM] >>
  log_structure_tac log_structure_rules
QED

Theorem compile_log_store_data_cons:
  !cenv x xs ty tys buf offset.
    compile_log_store_data cenv (x::xs) (ty::tys) buf offset =
    comp_ignore_bind (compile_log_store_data cenv [x] [ty] buf offset)
      (compile_log_store_data cenv xs tys buf (offset + type_memory_bytes cenv ty))
Proof
  rpt gen_tac >>
  simp[compile_log_store_data_def, comp_ignore_bind_def, comp_bind_def,
    comp_return_def, FUN_EQ_THM, LET_THM, pairTheory.UNCURRY]
QED

Theorem compile_log_store_data_split:
  !cenv x xs ty tys buf offset cs ret cs'.
    compile_log_store_data cenv (x::xs) (ty::tys) buf offset cs = (ret,cs') <=>
    ?mid. compile_log_store_data cenv [x] [ty] buf offset cs = ((),mid) /\
      compile_log_store_data cenv xs tys buf
        (offset + type_memory_bytes cenv ty) mid = (ret,cs')
Proof
  rpt gen_tac >>
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [compile_log_store_data_cons])) >>
  Cases_on `compile_log_store_data cenv [x] [ty] buf offset cs` >>
  rename1 `compile_log_store_data cenv [x] [ty] buf offset cs = (field_ret,mid)` >>
  Cases_on `field_ret` >> simp[comp_ignore_bind_def, comp_bind_def]
QED

Theorem compile_log_stmt_ci_mono:
  !cenv lctx ty event_id args cs.
    ci_mono cs (SND (compile_stmt cenv lctx ty (Log event_id args) cs))
Proof
  rpt gen_tac >>
  Cases_on `cenv.ce_event_info (nsid_to_string event_id)`
  >- simp[Once compile_stmt_def, LET_THM, ci_mono_emit_inst] >>
  rename1 `cenv.ce_event_info (nsid_to_string event_id) = SOME info` >>
  PairCases_on `info` >>
  asm_simp_tac (srw_ss()) [Once compile_stmt_def, LET_THM] >>
  log_structure_tac
    (compile_log_saved_topics_ci_mono ::
     ci_mono_compile_abi_encode_values_to_buf :: log_structure_rules) >>
  irule ci_mono_compile_ext_call_args >> simp[cj 1 compile_expr_ci_mono]
QED

Theorem compile_log_stmt_extends_insts:
  !cenv lctx ty event_id args cs cs'.
    compile_stmt cenv lctx ty (Log event_id args) cs = ((),cs') /\
    same_blocks cs cs' ==>
    cs'.cs_current_insts = cs.cs_current_insts ++ emitted_insts cs cs'
Proof
  rpt strip_tac >>
  `ci_mono cs cs'` by
    (mp_tac (Q.SPECL [`cenv`, `lctx`, `ty`, `event_id`, `args`, `cs`]
      compile_log_stmt_ci_mono) >> simp[]) >>
  `isPREFIX cs.cs_current_insts cs'.cs_current_insts` by
    gvs[ci_mono_def, same_blocks_def, cs_extends_def, APPEND_EQ_SELF] >>
  gvs[GSYM prefix_drop_equiv, emitted_insts_def]
QED

Theorem compile_log_stmt_trace:
  cenv.ce_event_info (nsid_to_string id) = SOME (hash,declared,flags) /\
  compile_stmt cenv lctx ty (Log id args) sa = ((),sf) ==>
  ?saved sm topics st.
    compile_ext_call_args compile_expr cenv [] (MAP (lowered_value_type cenv) args)
      args sa = (saved,sm) /\
    compile_log_saved_topics cenv
      (FST (split_log_ops (ZIP (saved,MAP (lowered_value_type cenv) args)) flags)) sm =
      (topics,st) /\
    ((SND (split_log_ops (ZIP (saved,MAP (lowered_value_type cenv) args)) flags) = [] /\
      ?buf sb. compile_alloc_buffer 0 st = (buf,sb) /\
        emit_inst LOG
          ((Lit (n2w (SUC (LENGTH topics))) :: REVERSE topics ++ [Lit (n2w hash)]) ++
           [Lit 0w; buf.buf_operand]) [] sb = ((),sf)) \/
     (SND (split_log_ops (ZIP (saved,MAP (lowered_value_type cenv) args)) flags) <> [] /\
      ?buf sb len se.
        compile_alloc_buffer
          (abi_size_bound cenv.ce_struct_fields
            (TupleT (MAP SND
              (SND (split_log_ops (ZIP (saved,MAP (lowered_value_type cenv) args)) flags))))) st =
          (buf,sb) /\
        compile_abi_encode_values_to_buf cenv buf.buf_operand
          (SND (split_log_ops (ZIP (saved,MAP (lowered_value_type cenv) args)) flags)) sb = (len,se) /\
        emit_inst LOG
          ((Lit (n2w (SUC (LENGTH topics))) :: REVERSE topics ++ [Lit (n2w hash)]) ++
           [len; buf.buf_operand]) [] se = ((),sf)))
Proof
  strip_tac >> qpat_x_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
  simp[Once compile_stmt_def, comp_bind_def, comp_return_def] >>
  qabbrev_tac `arg_types = MAP (lowered_value_type cenv) args` >>
  Cases_on `compile_ext_call_args compile_expr cenv [] arg_types args sa` >>
  rename1 `_ = (saved,sm)` >>
  Cases_on `split_log_ops (ZIP (saved,arg_types)) flags` >>
  rename1 `_ = (topic_rows,data_rows)` >> simp[] >>
  Cases_on `compile_log_saved_topics cenv topic_rows sm` >>
  rename1 `_ = (topics,st)` >> simp[] >>
  Cases_on `data_rows` >> simp[comp_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[comp_bind_def, comp_return_def]) >> strip_tac >>
  metis_tac[]
QED

Theorem compile_log_stmt_snapshot_code:
  cenv.ce_event_info (nsid_to_string id) = SOME (hash,declared,flags) /\
  compile_ext_call_args compile_expr cenv [] (MAP (lowered_value_type cenv) args)
    args sa = (saved,sm) /\
  compile_stmt cenv lctx ty (Log id args) sa = ((),sf) /\ fn_has_code sa sf fn ==>
  cs_extends sa sm /\ cs_extends sm sf /\ fn_has_code sa sm fn /\ fn_has_code sm sf fn
Proof
  strip_tac >>
  `ci_mono sa sm` by
    (qpat_assum `compile_ext_call_args _ _ _ _ _ sa = _`
       (fn eq => SUBST1_TAC (SYM (SIMP_RULE (srw_ss()) [] (Q.AP_TERM `SND` eq)))) >>
     irule ci_mono_compile_ext_call_args >> simp[cj 1 compile_expr_ci_mono]) >>
  `ci_mono sm sf` by
    (qpat_assum `compile_stmt _ _ _ _ _ = _` mp_tac >>
     simp_tac bool_ss [Once compile_stmt_def, LET_THM] >>
     asm_simp_tac (srw_ss()) [LET_THM] >> rewrite_tac[Once comp_bind_def] >>
     asm_simp_tac (srw_ss()) [LET_THM, pairTheory.UNCURRY] >>
     disch_then (fn th => SUBST1_TAC
       (SYM (SIMP_RULE (srw_ss()) [] (Q.AP_TERM `SND` th)))) >>
     log_structure_tac
       (compile_log_saved_topics_ci_mono ::
        ci_mono_compile_abi_encode_values_to_buf :: log_structure_rules)) >>
  fs[ci_mono_def] >> metis_tac[fn_has_code_split]
QED
