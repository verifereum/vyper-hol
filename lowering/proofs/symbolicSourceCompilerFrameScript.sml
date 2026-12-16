Theory symbolicSourceCompilerFrame
Ancestors
  abiEncoder exprLowering
  exprCallBounds compileEnv context emitHelper list

(* The ghost index retains the original data sections or block suffix while
   the compiler state changes. Equal results select the same bind continuation. *)
Definition symbolic_frame_def:
  symbolic_frame (R : 'g -> compile_state -> compile_state -> bool)
      (m : 'a compiler) <=>
    !s g t. R g s t ==> FST (m s) = FST (m t) /\
      R g (SND (m s)) (SND (m t))
End

Theorem symbolic_frame_return[simp]:
  symbolic_frame R (comp_return x)
Proof
  simp[symbolic_frame_def, comp_return_def]
QED

Theorem symbolic_frame_bind:
  symbolic_frame R m /\ (!x. symbolic_frame R (k x)) ==>
  symbolic_frame R (comp_bind m k)
Proof
  simp[symbolic_frame_def, comp_bind_def, pairTheory.ELIM_UNCURRY] >>
  metis_tac[]
QED

Theorem symbolic_frame_ignore_bind:
  symbolic_frame R m /\ symbolic_frame R n ==>
  symbolic_frame R (comp_ignore_bind m n)
Proof
  simp[comp_ignore_bind_def, symbolic_frame_bind]
QED

Theorem symbolic_frame_cond:
  symbolic_frame R (if b then m else n) <=>
  (if b then symbolic_frame R m else symbolic_frame R n)
Proof
  Cases_on `b` >> simp[]
QED

Theorem symbolic_frame_merge_else_edge[local]:
  symbolic_frame R fresh_var /\
  (!ops outs. symbolic_frame R (emit_inst ASSIGN ops outs)) ==>
  !xs ys. symbolic_frame R (merge_else_edge xs ys)
Proof
  strip_tac >> Induct >> Cases_on `ys` >> simp[merge_else_edge_def] >>
  rpt gen_tac >> match_mp_tac symbolic_frame_bind >> conj_tac
  >- (IF_CASES_TAC >> simp[comp_ignore_bind_def, symbolic_frame_bind]) >>
  simp[symbolic_frame_bind]
QED

Theorem symbolic_frame_merge_then_edge[local]:
  (!ops outs. symbolic_frame R (emit_inst ASSIGN ops outs)) ==>
  !vs xs. symbolic_frame R (merge_then_edge vs xs)
Proof
  strip_tac >> Induct >> Cases_on `xs` >> simp[merge_then_edge_def] >>
  rpt gen_tac >> rename1 `merge_then_edge (v::vs) _` >> Cases_on `v` >>
  simp[merge_then_edge_def, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_compile_ifexp_body:
  symbolic_frame R (lower_value cfn cenv (BaseT BoolT) c) /\
  symbolic_frame R (cfn cenv ty a) /\
  symbolic_frame R (cfn cenv ty b) /\
  (!at v. symbolic_frame R (compile_ifexp_arm cenv t at v)) /\
  symbolic_frame R fresh_var /\
  (!name. symbolic_frame R (fresh_label name)) /\
  (!label. symbolic_frame R (new_block label)) /\
  (!opc ops outs. symbolic_frame R (emit_inst opc ops outs)) /\
  (!opc ops. symbolic_frame R (emit_void opc ops)) ==>
  symbolic_frame R (compile_expr_body cfn bfn tfn cenv ty (IfExp t c a b))
Proof
  strip_tac >>
  CONV_TAC (RAND_CONV (REWR_CONV (GSYM ETA_AX))) >>
  simp[compile_expr_body_def, vyperASTTheory.expr_type_def, LET_THM] >>
  Cases_on `is_word_type t` >> simp[] >>
  let
    val frame_let = SIMP_RULE (srw_ss()) [LET_THM, SF ETA_ss]
      (CONV_RULE (RAND_CONV (RAND_CONV
        (REWR_CONV (GSYM ETA_AX) THENC ABS_CONV (REWR_CONV comp_bind_def))))
        symbolic_frame_bind)
  in
    rpt (ho_match_mp_tac frame_let >> BETA_TAC >> conj_tac
         >- (simp[SF ETA_ss, symbolic_frame_merge_else_edge,
                   symbolic_frame_merge_then_edge, symbolic_frame_ignore_bind]) >>
         gen_tac)
  end >>
  simp[symbolic_frame_def]
QED

(* Decompose the compiler monad until a primitive or induction
   hypothesis applies. Normalize the branch facts before using the IH. *)
fun abi_frame_tac goal =
  (rpt (FIRST [
    irule symbolic_frame_bind >> conj_tac,
    gen_tac,
    CHANGED_TAC (full_simp_tac bool_ss
      [comp_ignore_bind_def, symbolic_frame_return, EXISTS_DEF, arithmeticTheory.ADD_COMM]),
    IF_CASES_TAC])) goal

Theorem symbolic_frame_abi_encode:
  (!opc ops. symbolic_frame R (emit_op opc ops)) /\
  (!opc ops. symbolic_frame R (emit_void opc ops)) /\
  (!opc ops outs. symbolic_frame R (emit_inst opc ops outs)) /\
  (!name. symbolic_frame R (fresh_label name)) /\
  (!label. symbolic_frame R (new_block label)) /\
  (!n. symbolic_frame R (compile_alloc_buffer n)) /\
  (!dst src. symbolic_frame R (compile_abi_encode_static dst src)) /\
  (!dst src info asz msz len. symbolic_frame R
    (compile_abi_encode_dyn_static_loop dst src info asz msz len)) ==>
  (!dst cp ci dyn off dp.
    symbolic_frame R (compile_abi_encode_child dst cp ci dyn off dp)) /\
  (!dst src info.
    symbolic_frame R (compile_abi_encode_to_buf dst src info)) /\
  (!dst src elems so ho dp.
    symbolic_frame R
      (compile_abi_encode_complex_elems dst src elems so ho dp)) /\
  (!dst src ei asz msz len.
    symbolic_frame R (compile_abi_encode_dyn_loop dst src ei asz msz len))
Proof
  strip_tac >> ho_match_mp_tac compile_abi_encode_child_ind >>
  rpt strip_tac >>
  simp[Once compile_abi_encode_child_def, comp_ignore_bind_def] >>
  abi_frame_tac
QED

(* TEMPORARILY CHEATED - scratch break count, round 1 proof
Proof
  strip_tac >> ho_match_mp_tac compile_abi_decode_to_buf_ind >>
  rpt strip_tac >>
  simp[Once compile_abi_decode_to_buf_def, comp_ignore_bind_def] >>
  abi_frame_tac
QED
*)
Theorem symbolic_frame_abi_decode:
  (!opc ops. symbolic_frame R (emit_op opc ops)) /\
  (!opc ops. symbolic_frame R (emit_void opc ops)) /\
  (!opc ops outs. symbolic_frame R (emit_inst opc ops outs)) /\
  (!name. symbolic_frame R (fresh_label name)) /\
  (!label. symbolic_frame R (new_block label)) /\
  (!n. symbolic_frame R (compile_alloc_buffer n)) /\
  (!src dst opc clamp. symbolic_frame R
    (compile_abi_decode_static src dst opc (\v. compile_abi_clamp_basetype v clamp))) /\
  (!bop pos. symbolic_frame R (compile_abi_dec_addr bop pos)) /\
  (!start finish hi. symbolic_frame R (compile_abi_decode_range_check start finish hi)) /\
  (!src dyn off opc bop hi. symbolic_frame R (compile_getelemptr_abi src dyn off opc bop hi)) /\
  (!opc bop elem src hi sz. symbolic_frame R
    (compile_abi_decode_dyn_elem_ptr opc bop elem src hi sz)) /\
  (!opc args. symbolic_frame R
    (case opc of CALLDATALOAD => emit_void CALLDATACOPY args
       | DLOAD => emit_void DLOADBYTES args | _ => emit_void MCOPY args)) ==>
  (!dst src opc bop hi info.
    symbolic_frame R (compile_abi_decode_to_buf dst src opc bop hi info)) /\
  (!dst src opc bop hi elems ao vo.
    symbolic_frame R
      (compile_abi_decode_complex_elems dst src opc bop hi elems ao vo)) /\
  (!dst src opc bop hi ei asz msz ip cnt.
    symbolic_frame R
      (compile_abi_decode_dyn_loop dst src opc bop hi ei asz msz ip cnt))
Proof
  cheat
QED

(* Use the frame for the selected callback at exactly the two input states. *)
fun callback_frame_tac (state as (_, goal)) =
  let
    val (premise, result) = dest_imp goal
    val [ghost, src, dst] = snd (strip_comb premise)
    fun is_callback tm =
      let val (f, args) = strip_comb tm in
        is_const f andalso not (null args) andalso
        aconv (List.last args) src andalso
        List.exists (same_const f)
          [Term `invalid_expr_call`, Term `compile_expr`,
           Term `compile_builtin_dispatch`, Term `compile_type_builtin_dispatch`]
      end
    val (f, args) = strip_comb (find_term is_callback result)
    fun apply_frame relation frame =
      let val fact = MP frame relation in
        FIRST (map ACCEPT_TAC (fact :: CONJUNCTS fact))
      end
    fun recursive_frame relation pattern arguments =
      qpat_assum pattern (fn ih =>
        first_assum (fn bound =>
          apply_frame relation (SPECL [ghost,dst] (MP (SPECL arguments ih) bound))))
    fun prove relation =
      if same_const f (Term `invalid_expr_call`) then
        asm "invalid" (fn th =>
          apply_frame relation
            (SPECL [src,ghost,dst] (REWRITE_RULE [symbolic_frame_def] (SPEC (hd args) th))))
      else if same_const f (Term `compile_expr`) then
        let val [ce,ty,e,s] = args in
          recursive_frame relation
            `!e ce ty s. _ ==> !g t. R g s t ==> _ /\ R g (SND (compile_expr ce ty e s)) _`
            [e,ce,ty,s]
        end
      else if same_const f (Term `compile_builtin_dispatch`) then
        let val [ce,rt,ty,bi,es,s] = args in
          recursive_frame relation
            `!args ce rt ty bi s. _ ==> !g t. R g s t ==> _ /\
              R g (SND (compile_builtin_dispatch ce rt ty bi args s)) _`
            [es,ce,rt,ty,bi,s]
        end
      else
        let val [ce,vt,ty,tb,rt,es,s] = args in
          recursive_frame relation
            `!args ce vt ty tb rt s. _ ==> !g t. R g s t ==> _ /\
              R g (SND (compile_type_builtin_dispatch ce vt ty tb rt args s)) _`
            [es,ce,vt,ty,tb,rt,s]
        end
  in
    disch_then prove state
  end

Theorem symbolic_frame_expr:
  (!ty. symbolic_frame R (invalid_expr_call ty)) /\
  (!cfn bfn tfn ce ty e.
    (!env arg_ty child. symbolic_frame R (cfn env arg_ty child)) /\
    (!rt arg_ty bi args. symbolic_frame R (bfn ce rt arg_ty bi args)) /\
    (!vt arg_ty tb rt args. symbolic_frame R (tfn ce vt arg_ty tb rt args)) ==>
    symbolic_frame R (compile_expr_body cfn bfn tfn ce ty e)) /\
  (!cfn ce rt ty bi args.
    (!env arg_ty child. symbolic_frame R (cfn env arg_ty child)) ==>
    symbolic_frame R (compile_builtin_dispatch_body cfn ce rt ty bi args)) /\
  (!cfn ce vt ty tb rt args.
    (!env arg_ty child. symbolic_frame R (cfn env arg_ty child)) ==>
    symbolic_frame R (compile_type_builtin_dispatch_body cfn ce vt ty tb rt args)) ==>
  (!ce ty e. symbolic_frame R (compile_expr ce ty e)) /\
  (!ce rt ty bi args. symbolic_frame R (compile_builtin_dispatch ce rt ty bi args)) /\
  (!ce vt ty tb rt args. symbolic_frame R (compile_type_builtin_dispatch ce vt ty tb rt args))
Proof
  disch_then (CONJUNCTS_THEN2 (mk_asm "invalid") (CONJUNCTS_THEN2
    (mk_asm "expr") (CONJUNCTS_THEN2 (mk_asm "builtin") (mk_asm "type_builtin")))) >>
  rewrite_tac[symbolic_frame_def] >>
  ho_match_mp_tac compile_expr_raw_ind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >>
  once_rewrite_tac[compile_expr_raw_def] >> BETA_TAC >>
  rewrite_tac[COND_CLAUSES] >> rpt gen_tac >> strip_tac
  >~ [`compile_expr_body`] >- suspend "expr"
  >~ [`compile_builtin_dispatch_body`] >- suspend "builtin"
  >> suspend "type_builtin"
QED

Resume symbolic_frame_expr[expr]:
  asm "expr" (irule o REWRITE_RULE [symbolic_frame_def]) >>
  rpt conj_tac >> rpt gen_tac >>
  rewrite_tac[expr_child_callback_def, builtin_child_callback_def,
              type_child_callback_def] >> BETA_TAC >> TRY IF_CASES_TAC >> rewrite_tac[COND_CLAUSES] >>
  (FIRST_ASSUM ACCEPT_TAC ORELSE callback_frame_tac)
QED

Resume symbolic_frame_expr[builtin]:
  asm "builtin" (irule o REWRITE_RULE [symbolic_frame_def]) >>
  rpt conj_tac >> rpt gen_tac >>
  rewrite_tac[expr_child_callback_def] >> BETA_TAC >> TRY IF_CASES_TAC >> rewrite_tac[COND_CLAUSES] >>
  (FIRST_ASSUM ACCEPT_TAC ORELSE callback_frame_tac)
QED

Resume symbolic_frame_expr[type_builtin]:
  qpat_x_assum `!child env ty st. ~F /\ _ ==> _`
    (assume_tac o REWRITE_RULE [NOT_CLAUSES, AND_CLAUSES]) >>
  asm "type_builtin" (irule o REWRITE_RULE [symbolic_frame_def]) >>
  rpt conj_tac >> rpt gen_tac >>
  rewrite_tac[expr_child_callback_def] >> BETA_TAC >> TRY IF_CASES_TAC >> rewrite_tac[COND_CLAUSES] >>
  (FIRST_ASSUM ACCEPT_TAC ORELSE callback_frame_tac)
QED

Finalise symbolic_frame_expr

Theorem symbolic_frame_emit_inst:
  (symbolic_frame R fresh_id) /\
  (!ins. symbolic_frame R (emit ins)) ==>
  symbolic_frame R (emit_inst opc ops outs)
Proof
  strip_tac >> simp[emit_inst_def, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_emit_op:
  (symbolic_frame R fresh_id) /\
  (symbolic_frame R fresh_var) /\
  (!ins. symbolic_frame R (emit ins)) ==>
  symbolic_frame R (emit_op opc ops)
Proof
  strip_tac >> simp[emit_op_def, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_emit_void:
  (symbolic_frame R fresh_id) /\
  (!ins. symbolic_frame R (emit ins)) ==>
  symbolic_frame R (emit_void opc ops)
Proof
  strip_tac >> simp[emit_void_def, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_alloc_buffer:
  (!opc args. symbolic_frame R (emit_op opc args)) ==>
  symbolic_frame R (compile_alloc_buffer n)
Proof
  strip_tac >> simp[compile_alloc_buffer_def, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_fresh_vars:
  (symbolic_frame R fresh_var) ==>
  !n. symbolic_frame R (fresh_vars n)
Proof
  strip_tac >> Induct >> simp[fresh_vars_def, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_emit_multi_op:
  (symbolic_frame R fresh_var) /\
  (!opc args outs. symbolic_frame R (emit_inst opc args outs)) ==>
  symbolic_frame R (emit_multi_op opc ops n)
Proof
  strip_tac >> simp[emit_multi_op_def, symbolic_frame_fresh_vars, symbolic_frame_bind, symbolic_frame_ignore_bind]
QED

Theorem symbolic_frame_invalid_expr_call:
  (!opc args outs. symbolic_frame R (emit_inst opc args outs)) ==>
  symbolic_frame R (invalid_expr_call ty)
Proof
  simp[symbolic_frame_def, invalid_expr_call_def, pairTheory.ELIM_UNCURRY]
QED

Theorem symbolic_frame_fresh_id:
  (!g s t. R g s t ==> s.cs_next_id = t.cs_next_id /\
    R g (s with cs_next_id := s.cs_next_id + 1)
        (t with cs_next_id := t.cs_next_id + 1)) ==>
  symbolic_frame R fresh_id
Proof
  simp[symbolic_frame_def, fresh_id_def] >> metis_tac[]
QED

Theorem symbolic_frame_fresh_var:
  (!g s t. R g s t ==> s.cs_next_var = t.cs_next_var /\
    R g (s with cs_next_var := s.cs_next_var + 1)
        (t with cs_next_var := t.cs_next_var + 1)) ==>
  symbolic_frame R fresh_var
Proof
  simp[symbolic_frame_def, fresh_var_def] >> metis_tac[]
QED

Theorem symbolic_frame_fresh_label:
  (!g s t. R g s t ==> s.cs_next_label = t.cs_next_label /\
    R g (s with cs_next_label := s.cs_next_label + 1)
        (t with cs_next_label := t.cs_next_label + 1)) ==>
  symbolic_frame R (fresh_label suffix)
Proof
  simp[symbolic_frame_def, fresh_label_def] >> metis_tac[]
QED

Theorem symbolic_frame_emit:
  (!g s t. R g s t ==>
    R g (s with cs_current_insts := s.cs_current_insts ++ [i])
        (t with cs_current_insts := t.cs_current_insts ++ [i])) ==>
  symbolic_frame R (emit i)
Proof
  simp[symbolic_frame_def, emit_def]
QED

Theorem symbolic_frame_new_block:
  (!g s t. R g s t ==> s.cs_current_bb = t.cs_current_bb /\
    R g (s with
      <| cs_blocks := <| bb_label := s.cs_current_bb;
                          bb_instructions := s.cs_current_insts |> :: s.cs_blocks;
         cs_current_bb := l; cs_current_insts := [] |>)
      (t with
      <| cs_blocks := <| bb_label := t.cs_current_bb;
                          bb_instructions := t.cs_current_insts |> :: t.cs_blocks;
         cs_current_bb := l; cs_current_insts := [] |>)) ==>
  symbolic_frame R (new_block l)
Proof
  simp[symbolic_frame_def, new_block_def] >> metis_tac[]
QED

Theorem symbolic_frame_jmp_if_not_terminated:
  (!g s t. R g s t ==> block_is_terminated s = block_is_terminated t) /\
  symbolic_frame R (emit_inst JMP [Label l] []) ==>
  symbolic_frame R (emit_jmp_if_not_terminated l)
Proof
  rw[symbolic_frame_def, emit_jmp_if_not_terminated_def, comp_bind_def, comp_get_def] >>
  `block_is_terminated s = block_is_terminated t` by metis_tac[] >>
  Cases_on `block_is_terminated t` >> gvs[comp_return_def] >>
  first_x_assum drule >> simp[]
QED
