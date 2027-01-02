(* Scratch word-kind closure trial. *)
Theory ricfWordKindTrial
Ancestors
  exprLowering exprLoweringProps vyperTypeSystem loweringShapeDefs pointerConfinedDefs
  compileEnv emitHelper loweringStateRelDefs venomInst context exprCallBounds vyperAST
  list pred_set words finite_map string exprSimLayoutTransport exprSafeOperand exprWordOperand valueCopyBytes builtinMisc builtinSimple stmtLowering

val flat_bytestring_copy_len = SIMP_RULE (srw_ss()) [compile_bytestring_rounded_len_def,
  comp_bind_assoc, fragFuelTheory.comp_bind_return] compile_bytestring_copy_len_def;

Definition word_kind_closed_def:
  word_kind_closed (Q:num set) (insts:instruction list) (WK:string set) <=>
    !inst v. MEM inst insts /\ MEM v inst.inst_outputs /\ v IN WK ==>
      inst.inst_opcode <> ALLOCA /\ inst.inst_opcode <> DALLOCA /\
      (!idx. inst.inst_opcode = PARAM /\ inst.inst_operands = [Lit idx] ==>
             w2n idx NOTIN Q) /\
      (is_pointer_preserving_op inst.inst_opcode ==>
         !u. MEM (Var u) inst.inst_operands ==> u IN WK)
End

Definition comparison_guard_uses_def:
  comparison_guard_uses (code:instruction list) (names:string set) <=>
    !i v. MEM i code /\ v IN names /\ MEM (Var v) i.inst_operands ==>
      (i.inst_opcode = ISZERO \/ i.inst_opcode = OR \/
       i.inst_opcode = AND \/ i.inst_opcode = ASSERT) /\
      (!w. MEM w i.inst_outputs ==> w IN names)
End

Definition word_kind_extension_def:
  word_kind_extension Q cs WK cs' WK' <=>
    WK SUBSET WK' /\ word_kind_closed Q (state_insts cs') WK' /\
    (!v. v IN WK' ==> not_fresh_at cs' v) /\
    (!i x. MEM i (state_insts cs') /\ MEM x i.inst_outputs ==>
           not_fresh_at cs' x) /\
    (!u. u IN WK' /\ u NOTIN WK ==>
         ?n. cs.cs_next_var <= n /\ n < cs'.cs_next_var /\
             u = "%" ++ toString n)
End

Theorem word_kind_extension_trans:
  word_kind_extension Q a WA b WB /\ word_kind_extension Q b WB c WC /\
  a.cs_next_var <= b.cs_next_var /\ b.cs_next_var <= c.cs_next_var ==>
  word_kind_extension Q a WA c WC
Proof
  rw[word_kind_extension_def] >>
  gvs[SUBSET_DEF] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS,
                               arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem word_kind_extension_emit_op_keep:
  word_kind_closed Q (state_insts cs) WK /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  emit_op opc ops cs = (op, cs') ==>
  word_kind_extension Q cs WK cs' WK
Proof
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def, state_insts_def, all_blocks_def,
       MAP_APPEND, FLAT_APPEND, word_kind_extension_def, word_kind_closed_def,
       not_fresh_at_def, mk_inst_def, ASCIInumbersTheory.toString_11] >>
  rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,
                                    arithmeticTheory.LESS_EQ_ADD]
QED

Theorem compile_attribute_word_kind_frame:
  (!v st. cfn cenv (ty:type) base_e cs = (v,st) ==>
          cs.cs_next_var <= st.cs_next_var /\
          ?WM. word_kind_extension Q cs WK st WM) /\
  compile_attribute cfn cenv ret_ty ty base_e fld cs = (vv,cs') ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (?p. vv = LocatedValue ret_ty p)
Proof
  simp[compile_attribute_def, comp_bind_def, comp_return_def] >>
  Cases_on `cfn cenv ty base_e cs` >>
  rename1 `cfn cenv ty base_e cs = (base_vv,mid)` >> simp[] >>
  rpt (pairarg_tac >> gvs[]) >> rpt strip_tac >>
  gvs[] >>
  `word_kind_extension Q mid WM cs' WM` by
    (irule word_kind_extension_emit_op_keep >>
     fs[word_kind_extension_def] >> metis_tac[]) >>
  `mid.cs_next_var <= cs'.cs_next_var` by
    (gvs[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
        emit_def, fresh_var_def, fresh_id_def]) >>
  qexists_tac `WM` >> simp[] >> metis_tac[word_kind_extension_trans]
QED

(* Internal strengthening: the frame and its witness are independent of typing. *)
Definition word_kind_general_claim_def:
  word_kind_general_claim <=>
  (!cenv ty e cs. !vv cs' Q WK.
    compile_expr cenv ty e cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!env. well_typed_expr env e /\
           (!id t. FLOOKUP env.var_types id = SOME t ==>
              well_formed_type env.type_defs t) /\
           (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
              cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
           is_word_type (expr_type e) ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty bi args cs. !vv cs' Q WK.
    compile_builtin_dispatch cenv ann ty bi args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!env. well_typed_expr env (Builtin ann bi args) /\
           (!id t. FLOOKUP env.var_types id = SOME t ==>
              well_formed_type env.type_defs t) /\
           (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
              cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
           is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty tb ret_ty args cs. !vv cs' Q WK.
    compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (!env. well_typed_expr env (TypeBuiltin ann tb ret_ty args) /\
           (!id t. FLOOKUP env.var_types id = SOME t ==>
              well_formed_type env.type_defs t) /\
           (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
              cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
           is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK')))
End

Theorem compile_expr_word_kind_general:
  word_kind_general_claim
Proof
  REWRITE_TAC [word_kind_general_claim_def] >>
  ho_match_mp_tac compile_expr_ind >> rpt conj_tac
  >- suspend "general_expr"
  >- suspend "general_builtin"
  >> suspend "general_type_builtin"
QED

Theorem compile_expr_word_kind_mutual_from_general:
  word_kind_general_claim ==>
  ((!cenv ty e cs. !env vv cs' Q WK.
    well_typed_expr env e /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_expr cenv ty e cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type (expr_type e) ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty bi args cs. !env vv cs' Q WK.
    well_typed_expr env (Builtin ann bi args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_builtin_dispatch cenv ann ty bi args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty tb ret_ty args cs. !env vv cs' Q WK.
    well_typed_expr env (TypeBuiltin ann tb ret_ty args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))))
Proof
  rw[word_kind_general_claim_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' WM` >>
  qexists_tac `WM` >> simp[] >>
  first_x_assum (qspec_then `env` mp_tac) >> simp[] >> metis_tac[]
QED

Theorem word_kind_extension_refl:
  word_kind_closed Q (state_insts cs) WK /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) ==>
  word_kind_extension Q cs WK cs WK
Proof
  simp[word_kind_extension_def] >> metis_tac[]
QED

Theorem word_kind_extension_emit_op_add:
  word_kind_closed Q (state_insts cs) WK /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\
  (is_pointer_preserving_op opc ==>
    !v. MEM (Var v) ops ==> v IN WK) /\
  emit_op opc ops cs = (op,cs') ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!u. op = Var u ==> u IN WK')
Proof
  simp[emit_op_def, comp_bind_def, comp_ignore_bind_def, comp_return_def,
       fresh_id_def, fresh_var_def, emit_def] >>
  rpt strip_tac >> gvs[] >>
  `("%" ++ toString cs.cs_next_var) NOTIN WK` by
    (strip_tac >> first_x_assum drule >> simp[not_fresh_at_def] >> metis_tac[]) >>
  `!i. MEM i (state_insts cs) ==>
       ~MEM ("%" ++ toString cs.cs_next_var) i.inst_outputs` by
    (rpt strip_tac >> first_x_assum drule_all >>
     simp[not_fresh_at_def] >> metis_tac[]) >>
  qexists_tac `("%" ++ toString cs.cs_next_var) INSERT WK` >>
  fs[state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND,
     word_kind_extension_def, word_kind_closed_def, not_fresh_at_def,
     mk_inst_def, ASCIInumbersTheory.toString_11, SUBSET_DEF] >>
  rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS,
                                    arithmeticTheory.LESS_EQ_ADD]
QED

val word_load_tac =
  rpt strip_tac >> drule_at Any word_kind_extension_emit_op_add >>
  simp[is_pointer_preserving_op_def] >> metis_tac[];

Theorem compile_ptr_load_word_kind:
  word_kind_closed Q (state_insts cs) WK /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
         not_fresh_at cs x) /\
  compile_ptr_load is_ctor imm loc addr cs = (op,cs') ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!u. op = Var u ==> u IN WK')
Proof
  Cases_on `loc` >> simp[compile_ptr_load_def]
  >~ [`compile_imm_load_word _ _ _ _ = _`] >-
    (Cases_on `is_ctor` >> simp[compile_imm_load_word_def]
     >- (Cases_on `imm` >> simp[comp_bind_def] >- word_load_tac >>
         rpt strip_tac >> pairarg_tac >> gvs[] >>
         rename1 `emit_op ADD _ cs = (_,mid)` >>
         rename1 `emit_op ILOAD [load_addr] mid = (op,cs')` >>
         `word_kind_extension Q cs WK mid WK` by
           metis_tac[word_kind_extension_emit_op_keep] >>
         `?WM. word_kind_extension Q mid WK cs' WM /\
               (!u. op = Var u ==> u IN WM)` by
           (irule word_kind_extension_emit_op_add >>
            fs[word_kind_extension_def] >>
            conj_tac >- metis_tac[] >>
            qexistsl_tac [`ILOAD`,`[load_addr]`] >>
            simp[is_pointer_preserving_op_def]) >>
         `cs.cs_next_var <= mid.cs_next_var /\ mid.cs_next_var <= cs'.cs_next_var` by
           metis_tac[ci_mono_emit_op, ci_mono_def, pairTheory.SND] >>
         qexists_tac `WM` >> simp[] >> metis_tac[word_kind_extension_trans]) >>
     word_load_tac) >> word_load_tac
QED

Theorem compile_expr_word_value_word_kind_from_general:
  word_kind_general_claim ==>
  (!env cenv e cs op cs' Q WK.
    well_typed_expr env e /\ is_word_type (expr_type e) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    lower_value compile_expr cenv (expr_type e) e cs = (op, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. WK SUBSET WK' /\ word_kind_closed Q (state_insts cs') WK' /\
          (!v. v IN WK' ==> not_fresh_at cs' v) /\
          (!i x. MEM i (state_insts cs') /\ MEM x i.inst_outputs ==>
                 not_fresh_at cs' x) /\
          (!u. u IN WK' /\ u NOTIN WK ==>
             ?n. cs.cs_next_var <= n /\ n < cs'.cs_next_var /\
                 u = "%" ++ toString n) /\
          (!u. op = Var u ==> u IN WK'))
Proof
  strip_tac >> drule compile_expr_word_kind_mutual_from_general >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `lower_value _ _ _ _ _ = _` mp_tac >>
  simp[lower_value_def, comp_bind_def] >>
  Cases_on `compile_expr cenv (expr_type e) e cs` >>
  rename1 `compile_expr cenv (expr_type e) e cs = (vv,mid)` >>
  simp[] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK mid WM` >>
  Cases_on `vv` >> gvs[vv_type_def, unwrap_value_def, comp_return_def]
  >- (qexists_tac `WM` >> fs[word_kind_extension_def] >> metis_tac[]) >>
  `?WC. word_kind_extension Q mid WM cs' WC /\
        (!u. op = Var u ==> u IN WC)` by
    (irule compile_ptr_load_word_kind >> fs[word_kind_extension_def] >> metis_tac[]) >>
  `cs.cs_next_var <= mid.cs_next_var` by metis_tac[compile_expr_grows] >>
  `mid.cs_next_var <= cs'.cs_next_var` by
    metis_tac[ci_mono_compile_ptr_load, ci_mono_def, pairTheory.SND] >>
  `word_kind_extension Q cs WK cs' WC` by metis_tac[word_kind_extension_trans] >>
  qexists_tac `WC` >> fs[word_kind_extension_def] >> metis_tac[]
QED

(* Common frame for compiler actions that do not add members to WK. *)
Definition word_kind_keep_def:
  word_kind_keep Q WK P m R <=>
    !cs v cs'. word_kind_extension Q cs WK cs WK /\ P cs /\
       m cs = (v,cs') ==>
       word_kind_extension Q cs WK cs' WK /\
       cs.cs_next_var <= cs'.cs_next_var /\ R v cs'
End

Theorem word_kind_keep_bind:
  word_kind_keep Q WK P m R /\
  (!v. word_kind_keep Q WK (R v) (f v) post) ==>
  word_kind_keep Q WK P (comp_bind m f) post
Proof
  rw[word_kind_keep_def, comp_bind_def] >>
  Cases_on `m cs` >> gvs[] >>
  rename1 `m cs = (a,mid)` >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  `word_kind_extension Q mid WK mid WK` by (fs[word_kind_extension_def] >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  metis_tac[word_kind_extension_trans, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem word_kind_keep_return:
  (!cs. P cs ==> R v cs) ==> word_kind_keep Q WK P (comp_return v) R
Proof
  simp[word_kind_keep_def, comp_return_def] >> metis_tac[]
QED

Theorem word_kind_keep_emit_op:
  word_kind_keep Q WK (K T) (emit_op opc ops) (K (K T))
Proof
  rw[word_kind_keep_def] >>
  `word_kind_extension Q cs WK cs' WK` by
    (irule word_kind_extension_emit_op_keep >> fs[word_kind_extension_def] >> metis_tac[]) >>
  metis_tac[ci_mono_emit_op, ci_mono_def, pairTheory.SND]
QED

Theorem word_kind_keep_emit_inst:
  word_kind_keep Q WK
    (\cs. EVERY (\x. x NOTIN WK /\ not_fresh_at cs x) outs)
    (emit_inst opc ops outs) (K (K T))
Proof
  rw[word_kind_keep_def, emit_inst_def, comp_bind_def, fresh_id_def,
     emit_def, state_insts_def, all_blocks_def, MAP_APPEND, FLAT_APPEND,
     word_kind_extension_def, word_kind_closed_def, mk_inst_def, EVERY_MEM,
     not_fresh_at_def] >>
  gvs[] >> metis_tac[]
QED

Theorem word_kind_keep_emit_void:
  word_kind_keep Q WK (K T) (emit_void opc ops) (K (K T))
Proof
  `emit_void opc ops = emit_inst opc ops []` by simp[emit_void_def, emit_inst_def] >>
  pop_assum SUBST1_TAC >>
  mp_tac (Q.INST [`outs` |-> `[]`] word_kind_keep_emit_inst) >> simp[combinTheory.K_DEF]
QED

Theorem word_kind_keep_conseq:
  word_kind_keep Q WK P m R /\
  (!cs. pre cs ==> P cs) /\ (!v cs. R v cs ==> post v cs) ==>
  word_kind_keep Q WK pre m post
Proof
  rw[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_frame:
  word_kind_keep Q WK P m R /\
  (!a b. A a /\ a.cs_next_var <= b.cs_next_var ==> A b) ==>
  word_kind_keep Q WK (\cs. P cs /\ A cs) m (\v cs. R v cs /\ A cs)
Proof
  rw[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_fresh_var:
  word_kind_keep Q WK (K T) fresh_var
    (\v cs. v NOTIN WK /\ not_fresh_at cs v)
Proof
  rw[word_kind_keep_def, fresh_var_def, state_insts_def, all_blocks_def,
     word_kind_extension_def, not_fresh_at_def, ASCIInumbersTheory.toString_11]
  >~ [`_ NOTIN WK`] >- (strip_tac >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  `cs.cs_next_var <= n` by decide_tac >> metis_tac[]
QED

Theorem word_kind_keep_fresh_label:
  word_kind_keep Q WK (K T) (fresh_label suffix) (K (K T))
Proof
  rw[word_kind_keep_def, fresh_label_def, state_insts_def, all_blocks_def,
     word_kind_extension_def, not_fresh_at_def] >> metis_tac[]
QED

Theorem word_kind_keep_new_block:
  word_kind_keep Q WK (K T) (new_block lbl) (K (K T))
Proof
  rw[word_kind_keep_def, new_block_def, state_insts_def, all_blocks_def,
     MAP_APPEND, FLAT_APPEND, word_kind_extension_def, not_fresh_at_def] >>
  metis_tac[]
QED

Theorem word_kind_keep_bind_plain:
  word_kind_keep Q WK (K T) m (K (K T)) /\
  (!v. word_kind_keep Q WK (K T) (f v) (K (K T))) ==>
  word_kind_keep Q WK (K T) (comp_bind m f) (K (K T))
Proof
  strip_tac >> irule word_kind_keep_bind >> qexists_tac `K (K T)` >> simp[]
QED

Theorem word_kind_keep_return_plain:
  word_kind_keep Q WK (K T) (comp_return v) (K (K T))
Proof
  irule word_kind_keep_return >> simp[]
QED

Theorem word_kind_keep_plain_under:
  word_kind_keep Q WK (K T) m (K (K T)) /\
  (!a b. A a /\ a.cs_next_var <= b.cs_next_var ==> A b) ==>
  word_kind_keep Q WK A m (K A)
Proof
  rw[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_bind_under:
  word_kind_keep Q WK A m (K A) /\
  (!v. word_kind_keep Q WK A (f v) (K A)) ==>
  word_kind_keep Q WK A (comp_bind m f) (K A)
Proof
  strip_tac >> irule word_kind_keep_bind >> qexists_tac `K A` >> simp[]
QED

Theorem word_kind_keep_emit_inst_under:
  (!cs. A cs ==> EVERY (\x. x NOTIN WK /\ not_fresh_at cs x) outs) /\
  (!a b. A a /\ a.cs_next_var <= b.cs_next_var ==> A b) ==>
  word_kind_keep Q WK A (emit_inst opc ops outs) (K A)
Proof
  rw[word_kind_keep_def] >>
  mp_tac (Q.INST [`outs` |-> `outs`, `opc` |-> `opc`, `ops` |-> `ops`]
                 word_kind_keep_emit_inst) >>
  simp[word_kind_keep_def] >> metis_tac[]
QED

val keep_plain_tac =
  REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_keep_return_plain,
                 irule word_kind_keep_emit_op,
                 irule word_kind_keep_emit_void,
                 irule word_kind_keep_fresh_label,
                 irule word_kind_keep_new_block]);

Theorem word_kind_keep_compile_ptr_load:
  word_kind_keep Q WK (K T) (compile_ptr_load is_ctor imm loc addr) (K (K T))
Proof
  Cases_on `loc` >> simp[compile_ptr_load_def, compile_imm_load_word_def]
  >~ [`if is_ctor then _ else _`] >-
    (Cases_on `is_ctor` >> Cases_on `imm` >> simp[] >> keep_plain_tac) >>
  keep_plain_tac
QED

Theorem word_kind_keep_compile_ptr_store:
  word_kind_keep Q WK (K T) (compile_ptr_store is_ctor imm loc addr v) (K (K T))
Proof
  Cases_on `loc` >> simp[compile_ptr_store_def, compile_imm_store_word_def]
  >~ [`if is_ctor then _ else _`] >-
    (Cases_on `is_ctor` >> Cases_on `imm` >> simp[comp_ignore_bind_def] >> keep_plain_tac) >>
  keep_plain_tac
QED

Theorem word_kind_keep_bind_fresh:
  (!v. word_kind_keep Q WK (\cs. v NOTIN WK /\ not_fresh_at cs v)
        (f v) (K (K T))) ==>
  word_kind_keep Q WK (K T) (comp_bind fresh_var f) (K (K T))
Proof
  strip_tac >> irule word_kind_keep_bind >>
  qexists_tac `\v cs. v NOTIN WK /\ not_fresh_at cs v` >>
  simp[word_kind_keep_fresh_var]
QED

Theorem word_kind_keep_under_final:
  word_kind_keep Q WK A m (K A) ==>
  word_kind_keep Q WK A m (K (K T))
Proof
  simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_emit_inst_empty:
  word_kind_keep Q WK (K T) (emit_inst opc ops []) (K (K T))
Proof
  mp_tac (Q.INST [`outs` |-> `[]`] word_kind_keep_emit_inst) >> simp[combinTheory.K_DEF]
QED

val keep_atoms = FIRST [irule word_kind_keep_emit_inst_empty,irule word_kind_keep_return_plain,
  irule word_kind_keep_emit_op, irule word_kind_keep_emit_void,
  irule word_kind_keep_fresh_label, irule word_kind_keep_new_block,
  irule word_kind_keep_compile_ptr_load, irule word_kind_keep_compile_ptr_store];

Theorem word_kind_keep_scaled_offset:
  word_kind_keep Q WK (K T)
    (if sc = 1 then emit_op ADD [op; Var ctr]
     else comp_bind (emit_op MUL [Var ctr; Lit (n2w sc)])
                    (\scaled. emit_op ADD [op; scaled])) (K (K T))
Proof
  Cases_on `sc = 1` >> simp[] >> keep_plain_tac
QED

Theorem word_kind_keep_reserved:
  word_kind_keep Q WK (\cs. ctr NOTIN WK /\ not_fresh_at cs ctr)
    (emit_inst opc ops [ctr]) (K (\cs. ctr NOTIN WK /\ not_fresh_at cs ctr))
Proof
  irule word_kind_keep_emit_inst_under >> simp[] >> metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_keep_word_copy_loop:
  word_kind_keep Q WK (K T)
    (compile_word_copy_loop_base src dst count_op ll sl ctor imm) (K (K T))
Proof
  simp[compile_word_copy_loop_base_def, comp_ignore_bind_def, LET_THM] >>
  REPEAT (FIRST [irule word_kind_keep_bind_fresh,
    irule word_kind_keep_bind_plain >> conj_tac, gen_tac >> BETA_TAC, keep_atoms]) >>
  irule word_kind_keep_under_final >>
  REPEAT (FIRST [irule word_kind_keep_bind_under >> conj_tac, gen_tac >> BETA_TAC]) >>
  FIRST [irule word_kind_keep_reserved, irule word_kind_keep_plain_under] >>
  simp[word_kind_keep_return_plain, word_kind_keep_emit_op, word_kind_keep_emit_void,
       word_kind_keep_emit_inst_empty, word_kind_keep_fresh_label,
       word_kind_keep_new_block, word_kind_keep_compile_ptr_load,
       word_kind_keep_compile_ptr_store, word_kind_keep_scaled_offset] >>
  metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_keep_alloc_buffer:
  word_kind_keep Q WK (K T) (compile_alloc_buffer sz) (K (K T))
Proof
  simp[compile_alloc_buffer_def] >> keep_plain_tac
QED

Theorem word_kind_keep_copy_memory:
  word_kind_keep Q WK (K T) (compile_copy_memory dst src sz) (K (K T))
Proof
  Cases_on `sz` >> simp[compile_copy_memory_def] >> keep_plain_tac
QED

Theorem word_kind_keep_bytestring_copy_len:
  word_kind_keep Q WK (K T) (compile_bytestring_copy_len op) (K (K T))
Proof
  simp[flat_bytestring_copy_len] >> keep_plain_tac
QED

Theorem word_kind_keep_store_bytestring:
  word_kind_keep Q WK (K T) (compile_store_bytestring src dst) (K (K T))
Proof
  simp[compile_store_bytestring_def] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_bytestring_copy_len,
                                            word_kind_keep_emit_void]
QED

Theorem word_kind_keep_store_same:
  word_kind_keep Q WK (K T) (compile_store_memory cenv src dst ty ty) (K (K T))
Proof
  simp[compile_store_memory_def, same_memory_layout_def, punnable_reflexive] >>
  Cases_on `is_word_type ty` >> simp[word_kind_keep_emit_void] >>
  Cases_on `is_bytestring_type ty` >>
  simp[word_kind_keep_store_bytestring, word_kind_keep_copy_memory]
QED

Theorem word_kind_keep_lit_byte_offset:
  word_kind_keep Q WK (K T) (compile_lit_byte_offset op off) (K (K T))
Proof
  Cases_on `off = 0` >> Cases_on `op` >>
  simp[compile_lit_byte_offset_def, word_kind_keep_return_plain, word_kind_keep_emit_op]
QED

Theorem word_kind_keep_imm_load_word:
  word_kind_keep Q WK (K T) (compile_imm_load_word ctor imm src) (K (K T))
Proof
  mp_tac (Q.INST [`loc` |-> `LocCode`, `is_ctor` |-> `ctor`, `addr` |-> `src`]
    word_kind_keep_compile_ptr_load) >> simp[compile_ptr_load_def]
QED

Theorem word_kind_keep_imm_copy:
  !n off. word_kind_keep Q WK (K T) (compile_imm_copy_to_memory ctor imm src dst n off) (K (K T))
Proof
  Induct >> simp[compile_imm_copy_to_memory_def, comp_ignore_bind_def, word_kind_keep_return_plain] >>
  gen_tac >> keep_plain_tac >>
  simp[word_kind_keep_lit_byte_offset, word_kind_keep_imm_load_word]
QED

Theorem word_kind_keep_ensure_memory:
  word_kind_keep Q WK (K T)
    (compile_ensure_in_memory op loc mem_bytes wc ctor imm) (K (K T))
Proof
  Cases_on `loc` >> Cases_on `wc = 1` >>
  simp[compile_ensure_in_memory_def, LET_THM, comp_ignore_bind_def,
       compile_storage_to_memory_def, compile_transient_to_memory_def,
       compile_word_copy_loop_def, compile_word_copy_loop_op_def] >>
  keep_plain_tac >>
  simp[word_kind_keep_alloc_buffer, word_kind_keep_imm_copy, word_kind_keep_word_copy_loop]
QED

Theorem word_kind_keep_unwrap:
  word_kind_keep Q WK (K T) (unwrap_value cenv vv) (K (K T))
Proof
  Cases_on `vv` >> simp[unwrap_value_def, word_kind_keep_return_plain] >>
  rename1 `is_word_type ty` >> Cases_on `is_word_type ty` >>
  simp[word_kind_keep_compile_ptr_load] >>
  rename1 `p.ptr_location` >> Cases_on `p.ptr_location` >>
  simp[word_kind_keep_return_plain, word_kind_keep_ensure_memory]
QED

Theorem word_kind_keep_materialize:
  word_kind_keep Q WK (K T) (compile_materialize_vv cenv ty vv) (K (K T))
Proof
  simp[compile_materialize_vv_def, comp_ignore_bind_def] >> keep_plain_tac >>
  simp[word_kind_keep_alloc_buffer, word_kind_keep_unwrap, word_kind_keep_store_same]
QED

Theorem word_kind_keep_snapshot:
  word_kind_keep Q WK (K T) (compile_snapshot_vv cenv do_copy vv) (K (K T))
Proof
  Cases_on `is_word_type (vv_type vv)` >> Cases_on `do_copy` >>
  simp[compile_snapshot_vv_def] >> keep_plain_tac >>
  simp[word_kind_keep_unwrap, word_kind_keep_materialize]
QED

Theorem word_kind_keep_mapping:
  word_kind_keep Q WK (K T) (compile_mapping_subscript base_op key_op) (K (K T))
Proof
  simp[compile_mapping_subscript_def, LET_THM, comp_ignore_bind_def] >>
  keep_plain_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_keep_tuple:
  word_kind_keep Q WK (K T) (compile_tuple_subscript base_op off) (K (K T))
Proof
  simp[compile_tuple_subscript_def, word_kind_keep_emit_op]
QED

Theorem word_kind_keep_hash:
  word_kind_keep Q WK (K T) (compile_bytestring_hash op) (K (K T))
Proof
  simp[compile_bytestring_hash_def] >> keep_plain_tac
QED

Theorem word_kind_keep_array:
  (!op. word_kind_keep Q WK (K T) (loader op) (K (K T))) ==>
  word_kind_keep Q WK (K T)
    (compile_array_subscript base_op idx_op dyn sc ws es signed loader) (K (K T))
Proof
  strip_tac >> Cases_on `dyn` >> Cases_on `signed` >>
  simp[compile_array_subscript_def, LET_THM, comp_ignore_bind_def] >>
  keep_plain_tac >> simp[]
QED

Definition word_kind_extend_def:
  word_kind_extend Q m R <=>
    !cs v cs' WK. word_kind_extension Q cs WK cs WK /\
      m cs = (v,cs') ==>
      ?WK'. word_kind_extension Q cs WK cs' WK' /\
            cs.cs_next_var <= cs'.cs_next_var /\ R v
End

Theorem word_kind_extend_bind:
  word_kind_extend Q m (K T) /\
  (!v. word_kind_extend Q (f v) R) ==>
  word_kind_extend Q (comp_bind m f) R
Proof
  rw[word_kind_extend_def, comp_bind_def] >>
  Cases_on `m cs` >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK mid W1` >>
  `word_kind_extension Q mid W1 mid W1` by
    (fs[word_kind_extension_def] >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexists_tac `WK'` >>
  metis_tac[word_kind_extension_trans, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem word_kind_extend_keep:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) ==>
  word_kind_extend Q m (K T)
Proof
  rw[word_kind_extend_def, word_kind_keep_def] >>
  qexists_tac `WK` >> metis_tac[]
QED

Theorem word_kind_extend_return:
  R v ==> word_kind_extend Q (comp_return v) R
Proof
  simp[word_kind_extend_def, comp_return_def] >> metis_tac[]
QED

Theorem word_kind_extend_lower_value:
  word_kind_extend Q (cfn cenv ty e) (K T) ==>
  word_kind_extend Q (lower_value cfn cenv ty e) (K T)
Proof
  rw[lower_value_def] >> irule word_kind_extend_bind >>
  simp[] >> gen_tac >> irule word_kind_extend_keep >> simp[word_kind_keep_unwrap]
QED

Theorem word_kind_extend_mapping_key:
  word_kind_extend Q (cfn cenv (expr_type e) e) (K T) ==>
  word_kind_extend Q (lower_mapping_key cfn cenv kt e) (K T)
Proof
  strip_tac >>
  drule word_kind_extend_lower_value >> strip_tac >>
  Cases_on `is_bytestring_type kt` >> Cases_on `bytestring_literal_hash e` >>
  simp[lower_mapping_key_def] >>
  FIRST [irule word_kind_extend_return >> simp[],
         irule word_kind_extend_bind >>
         simp[] >> gen_tac >> irule word_kind_extend_keep >> simp[word_kind_keep_hash]]
QED

Theorem word_kind_extend_snapshot_condition:
  word_kind_extend Q (if b then compile_snapshot_vv cenv T vv else comp_return vv) (K T)
Proof
  Cases_on `b` >> simp[] >>
  FIRST [irule word_kind_extend_return >> simp[],
         irule word_kind_extend_keep >> simp[word_kind_keep_snapshot]]
QED

Theorem word_kind_extend_subscript:
  word_kind_extend Q (cfn cenv ty base_e) (K T) /\
  word_kind_extend Q (cfn cenv ty idx_e) (K T) /\
  word_kind_extend Q (cfn cenv (expr_type idx_e) idx_e) (K T) ==>
  word_kind_extend Q (compile_subscript cfn cenv ret_ty ty base_e idx_e)
    (\vv. ?p. vv = LocatedValue ret_ty p)
Proof
  strip_tac >>
  simp[compile_subscript_def, LET_THM] >>
  irule word_kind_extend_bind >> simp[] >> gen_tac >> BETA_TAC >>
  irule word_kind_extend_bind >> simp[word_kind_extend_snapshot_condition] >>
  gen_tac >> BETA_TAC >>
  Cases_on `place_type cenv base_e` >> simp[]
  >~ [`lower_mapping_key _ _ _ _`] >-
    (REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                    gen_tac >> BETA_TAC,
                    irule word_kind_extend_return >> simp[],
                    irule word_kind_extend_mapping_key >> simp[],
                    irule word_kind_extend_keep >> simp[word_kind_keep_mapping]])) >>
  rename1 `ValPT base_ty` >> Cases_on `base_ty` >>
  simp[] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_extend_return >> simp[],
                 irule word_kind_extend_lower_value >> simp[],
                 irule word_kind_extend_keep >>
                 simp[word_kind_keep_tuple, word_kind_keep_array,
                      word_kind_keep_compile_ptr_load]])
QED

Resume compile_expr_word_kind_general[general_expr]:
  rpt gen_tac >> strip_tac >> Cases_on `e`
  >~ [`compile_expr _ _ (Attribute _ _ _) _`] >- suspend "general_attribute"
  >~ [`compile_expr _ _ (Subscript _ _ _) _`] >- suspend "general_subscript"
  >~ [`compile_expr _ _ (Call _ _ _ _) _`] >- suspend "general_call"
  >~ [`compile_expr _ _ (IfExp _ _ _ _) _`] >- suspend "general_ifexp"
  >~ [`compile_expr _ _ (Builtin _ _ _) _`] >- suspend "general_expr_builtin"
  >~ [`compile_expr _ _ (TypeBuiltin _ _ _ _) _`] >- suspend "general_expr_type_builtin"
  >~ [`compile_expr _ _ (Literal _ _) _`] >- suspend "general_literal"
  >~ [`compile_expr _ _ (Name _ _) _`] >- suspend "general_name"
  >~ [`compile_expr _ _ (StructLit _ _ _) _`] >- suspend "general_struct"
  >~ [`compile_expr _ _ (FlagMember _ _ _) _`] >- suspend "general_flag"
  >~ [`compile_expr _ _ (TopLevelName _ _) _`] >- suspend "general_top_name"
  >> suspend "general_pop"
QED

Resume compile_expr_word_kind_general[general_subscript]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (Subscript ann base_e idx_e) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Subscript ann base_e idx_e) + cenv_defaults_size cenv` >>
  `!ct e. MEM e [base_e;idx_e] ==> word_kind_extend Q
       (expr_child_callback sz compile_expr cenv ct e) (K T)` by
    (rpt strip_tac >>
     `expr_size e + cenv_defaults_size cenv < sz` by
       (gvs[Abbr`sz`, expr_size_def]) >>
     rw[word_kind_extend_def, expr_child_callback_def] >>
     rename1 `compile_expr cenv ct e st = (v,st')` >>
     `st.cs_next_var <= st'.cs_next_var` by metis_tac[compile_expr_grows] >>
     rename1 `word_kind_extension Q st WM st WM` >>
     qpat_x_assum `word_kind_extension Q st WM st WM` mp_tac >>
     simp[word_kind_extension_def] >> strip_tac >>
     qpat_x_assum `!e cenv ty cs. _ ==> !vv cs' Q WK. compile_expr _ _ _ _ = _ /\ _ ==> _` (qspecl_then [`e`,`cenv`,`ct`,`st`] mp_tac) >>
     simp[] >> disch_then (qspecl_then [`Q`,`WM`] mp_tac) >>
     simp[] >> impl_tac >- (first_assum ACCEPT_TAC) >>
     strip_tac >> rename1 `word_kind_extension Q st WM st' Wout` >>
     qexists_tac `Wout` >> fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `compile_expr cenv ty (Subscript ann base_e idx_e) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def] >>
  strip_tac >>
  `word_kind_extend Q
     (compile_subscript (expr_child_callback sz compile_expr) cenv ann ty base_e idx_e)
     (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_subscript >> simp[]) >>
  `compile_subscript (expr_child_callback sz compile_expr) cenv ann ty base_e idx_e cs = (vv,cs')` by
    (qpat_x_assum `compile_subscript _ _ _ _ _ _ _ = _` mp_tac >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[Abbr`sz`, expr_size_def]) >>
  pop_assum mp_tac >>
  qpat_x_assum `word_kind_extend Q _ (\vv. ?p. vv = LocatedValue ann p)` mp_tac >>
  simp[word_kind_extend_def] >> rpt strip_tac >>
  `word_kind_extension Q cs WK cs WK` by
    (simp[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!a b c d. word_kind_extension _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> gvs[vv_type_def, expr_type_def]
QED

Theorem word_kind_keep_byte_offset:
  word_kind_keep Q WK (K T) (compile_with_byte_offset op off) (K (K T))
Proof
  Cases_on `off` >> simp[compile_with_byte_offset_def, word_kind_keep_return_plain,
                          word_kind_keep_emit_op]
QED

Theorem word_kind_keep_copy_dynamic:
  word_kind_keep Q WK (K T) (compile_copy_memory_dynamic dst src n) (K (K T))
Proof
  simp[compile_copy_memory_dynamic_def, word_kind_keep_emit_void] >> keep_plain_tac
QED

val keep_sequence_tac =
  REPEAT (FIRST [irule word_kind_keep_bind_fresh,
                 irule word_kind_keep_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC, keep_atoms]) ;

val keep_reserved_tac =
  irule word_kind_keep_under_final >>
  REPEAT (FIRST [irule word_kind_keep_bind_under >> conj_tac, gen_tac >> BETA_TAC]) >>
  FIRST [irule word_kind_keep_reserved, irule word_kind_keep_plain_under] >>
  simp[word_kind_keep_return_plain, word_kind_keep_emit_op, word_kind_keep_emit_void,
       word_kind_keep_emit_inst_empty, word_kind_keep_fresh_label,
       word_kind_keep_new_block] >>
  metis_tac[not_fresh_at_mono];

Theorem word_kind_keep_typed_copy:
  (!cenv dst dst_ty src src_ty.
    word_kind_keep Q WK (K T) (compile_store_memory_typed cenv dst dst_ty src src_ty) (K (K T))) /\
  (!cenv dst src dst_tys src_tys dst_off src_off.
    word_kind_keep Q WK (K T) (compile_typed_copy_fields cenv dst src dst_tys src_tys dst_off src_off) (K (K T))) /\
  (!cenv dst dst_elem src src_elem len.
    word_kind_keep Q WK (K T) (compile_copy_sarray_typed cenv dst dst_elem src src_elem len) (K (K T))) /\
  (!cenv dst dst_elem capacity src src_elem.
    word_kind_keep Q WK (K T) (compile_copy_dynarray_typed cenv dst dst_elem capacity src src_elem) (K (K T))) /\
  (!cenv dst src dst_fields src_fields dst_off src_off.
    word_kind_keep Q WK (K T) (compile_struct_typed_copy cenv dst src dst_fields src_fields dst_off src_off) (K (K T)))
Proof
  ho_match_mp_tac compile_store_memory_typed_ind >>
  conj_tac >- suspend "dispatch" >>
  conj_tac >- simp[Once compile_store_memory_typed_def, word_kind_keep_return_plain] >>
  conj_tac >- simp[Once compile_store_memory_typed_def, word_kind_keep_return_plain] >>
  conj_tac >- suspend "fields" >>
  conj_tac >- suspend "sarray" >>
  conj_tac >- suspend "dynarray" >>
  conj_tac >- simp[Once compile_store_memory_typed_def, word_kind_keep_return_plain] >>
  suspend "struct"
QED

Resume word_kind_keep_typed_copy[dispatch]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def] >>
  IF_CASES_TAC >- (simp[comp_ignore_bind_def] >> keep_sequence_tac) >>
  IF_CASES_TAC >- simp[word_kind_keep_store_bytestring] >>
  IF_CASES_TAC >- simp[word_kind_keep_emit_void] >>
  Cases_on `dst_ty` >> Cases_on `src_ty` >>
  simp[word_kind_keep_copy_memory] >> gvs[] >>
  FIRST [first_assum irule,
    rename1 `ArrayT elem dst_len` >> Cases_on `dst_len` >>
    qmatch_goalsub_rename_tac `case src_len of Fixed _ => _ | Dynamic _ => _` >>
    Cases_on `src_len` >> gvs[word_kind_keep_copy_memory] >> first_assum irule]
QED

Resume word_kind_keep_typed_copy[fields]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def, LET_THM, comp_ignore_bind_def] >>
  keep_sequence_tac >> simp[word_kind_keep_byte_offset]
QED

Resume word_kind_keep_typed_copy[sarray]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def, LET_THM, comp_ignore_bind_def] >>
  IF_CASES_TAC >- simp[word_kind_keep_copy_memory] >>
  keep_sequence_tac >> keep_reserved_tac
QED

Resume word_kind_keep_typed_copy[dynarray]:
  rpt gen_tac >> strip_tac >> simp[Once compile_store_memory_typed_def, LET_THM, comp_ignore_bind_def] >>
  keep_sequence_tac >>
  IF_CASES_TAC >> simp[] >> keep_sequence_tac >>
  simp[word_kind_keep_copy_dynamic] >> keep_reserved_tac
QED

Resume word_kind_keep_typed_copy[struct]:
  rpt gen_tac >> strip_tac >>
  simp[Once compile_store_memory_typed_def, LET_THM, comp_ignore_bind_def] >>
  pairarg_tac >> gvs[] >>
  keep_sequence_tac >> simp[word_kind_keep_byte_offset]
QED

Finalise word_kind_keep_typed_copy

Theorem word_kind_keep_store_memory:
  word_kind_keep Q WK (K T) (compile_store_memory cenv src dst dty sty) (K (K T))
Proof
  simp[compile_store_memory_def] >> rpt IF_CASES_TAC >>
  simp[word_kind_keep_emit_void, word_kind_keep_store_bytestring,
       word_kind_keep_typed_copy, word_kind_keep_copy_memory]
QED

Theorem word_kind_keep_fresh_vars:
  !n. word_kind_keep Q WK (K T) (fresh_vars n)
    (\outs st. EVERY (\v. v NOTIN WK /\ not_fresh_at st v) outs)
Proof
  Induct >> simp[fresh_vars_def] >- (irule word_kind_keep_return >> simp[]) >>
  irule word_kind_keep_bind >>
  qexists_tac `\v st. v NOTIN WK /\ not_fresh_at st v` >>
  simp[word_kind_keep_fresh_var] >>
  gen_tac >> BETA_TAC >> irule word_kind_keep_bind >>
  qexists_tac `\vs st. (v NOTIN WK /\ not_fresh_at st v) /\
       EVERY (\x. x NOTIN WK /\ not_fresh_at st x) vs` >>
  conj_tac >>
  FIRST [(gen_tac >> BETA_TAC >> irule word_kind_keep_return >> simp[]),
         (rw[word_kind_keep_def] >>
          qpat_x_assum `word_kind_keep _ _ _ (fresh_vars n) _` mp_tac >>
          simp[word_kind_keep_def] >> metis_tac[not_fresh_at_mono])]
QED

Theorem word_kind_keep_emit_multi:
  word_kind_keep Q WK (K T) (emit_multi_op opc ops n) (K (K T))
Proof
  simp[emit_multi_op_def, comp_ignore_bind_def] >>
  irule word_kind_keep_bind >>
  qexists_tac `\outs st. EVERY (\v. v NOTIN WK /\ not_fresh_at st v) outs` >>
  simp[word_kind_keep_fresh_vars] >>
  gen_tac >> BETA_TAC >> irule word_kind_keep_bind >>
  qexists_tac `K (K T)` >>
  simp[word_kind_keep_emit_inst, word_kind_keep_return_plain]
QED

Theorem word_kind_keep_store_results:
  !ops off. word_kind_keep Q WK (K T) (store_multi_results buf ops off) (K (K T))
Proof
  Induct >> simp[store_multi_results_def, word_kind_keep_return_plain, comp_ignore_bind_def] >>
  gen_tac >> keep_sequence_tac >> simp[]
QED

Theorem word_kind_extend_stage_args:
  !es flags tys.
    (!e. MEM e es ==> word_kind_extend Q (cfn cenv (expr_type e) e) (K T)) ==>
    word_kind_extend Q (compile_stage_intcall_args cfn cenv es flags tys) (K T)
Proof
  Induct >- simp[compile_stage_intcall_args_def, word_kind_extend_return] >>
  rpt gen_tac >> strip_tac >> Cases_on `flags` >> Cases_on `tys` >>
  TRY (rename1 `compile_stage_intcall_args _ _ _ (flag::_) (_::_)` >> Cases_on `flag`) >>
  simp[compile_stage_intcall_args_def, LET_THM, comp_ignore_bind_def] >>
  fs[] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_extend_return >> simp[],
                 first_assum irule >> simp[] >> NO_TAC,
                 irule word_kind_extend_keep >>
                 simp[word_kind_keep_alloc_buffer, word_kind_keep_unwrap, word_kind_keep_emit_void,
                      word_kind_keep_store_memory, word_kind_keep_store_bytestring] >> NO_TAC,
                 IF_CASES_TAC >> simp[]]) >>
  simp[]
QED

Theorem word_kind_extend_intcall_frame:
  (!e. MEM e args ==> word_kind_extend Q (cfn cenv (expr_type e) e) (K T)) /\
  (!e. MEM e (omitted_defaults cenv (nsid_to_string fid) (LENGTH args)) ==>
       word_kind_extend Q
         (cfn (cenv_without_defaults cenv (nsid_to_string fid)) (expr_type e) e) (K T)) ==>
  word_kind_extend Q (compile_call cfn cenv ret_ty ty (IntCall abstr fid) args dflt)
    (\vv. vv_type vv = cenv.ce_func_return_type (nsid_to_string fid) /\
          !t u. vv <> StackValue t (Var u))
Proof
  strip_tac >>
  qabbrev_tac `name = nsid_to_string fid` >>
  Cases_on `cenv.ce_func_info name` >>
  rename1 `cenv.ce_func_info name = (nret,ret_info)` >>
  Cases_on `ret_info` >>
  rename1 `cenv.ce_func_info name = (nret,bufsz,flags)` >>
  qabbrev_tac `argtys = TAKE (LENGTH args + LENGTH (omitted_defaults cenv name (LENGTH args)))
                               (cenv.ce_func_param_types name)` >>
  qabbrev_tac `default_es = omitted_defaults cenv name (LENGTH args)` >>
  qabbrev_tac `lbl = internal_fn_label (cenv.ce_func_ids name) name
                            (cenv.ce_func_param_types name) cenv.ce_is_ctor` >>
  `word_kind_extend Q (compile_stage_intcall_args cfn cenv args flags argtys) (K T)` by
    (irule word_kind_extend_stage_args >> simp[]) >>
  `word_kind_extend Q
     (compile_stage_intcall_args cfn (cenv_without_defaults cenv name) default_es
       (DROP (LENGTH args) flags) (DROP (LENGTH args) argtys)) (K T)` by
    (irule word_kind_extend_stage_args >> simp[]) >>
  `compile_call cfn cenv ret_ty ty (IntCall abstr fid) args dflt =
    comp_bind
      (if nret > 0 then
          comp_bind (compile_alloc_buffer (32 * nret)) (\b. comp_return (SOME b))
       else if bufsz > 0 then
          comp_bind (compile_alloc_buffer bufsz) (\b. comp_return (SOME b))
       else comp_return NONE)
      (\rb. comp_bind (compile_stage_intcall_args cfn cenv args flags argtys)
        (\sup. comp_bind
           (compile_stage_intcall_args cfn (cenv_without_defaults cenv name) default_es
             (DROP (LENGTH args) flags) (DROP (LENGTH args) argtys))
           (\ds. if nret > 0 then
             comp_bind (emit_multi_op INVOKE (Label lbl :: (sup ++ ds)) nret)
               (\rs. comp_bind (store_multi_results (THE rb).buf_operand rs 0)
                     (\u. comp_return (LocatedValue (cenv.ce_func_return_type name) (base_ptr (THE rb)))))
             else comp_bind
               (emit_void INVOKE (Label lbl ::
                 ((case rb of NONE => [] | SOME b => [b.buf_operand]) ++ sup ++ ds)))
               (\u. comp_return (case rb of
                    NONE => StackValue (cenv.ce_func_return_type name) (Lit 0w)
                  | SOME b => LocatedValue (cenv.ce_func_return_type name) (base_ptr b))))))` by
    (gvs[Abbr`name`, Abbr`argtys`, Abbr`default_es`, Abbr`lbl`] >>
     simp[FUN_EQ_THM, compile_call_def, comp_bind_def, comp_return_def] >>
     rpt gen_tac >>
     Cases_on `nret > 0` >> Cases_on `bufsz > 0` >>
     simp[comp_bind_def, comp_return_def] >>
     rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def])) >>
  pop_assum SUBST1_TAC >>
  irule word_kind_extend_bind >> conj_tac
  >~ [`word_kind_extend Q (if nret > 0 then _ else _) (K T)`] >-
    (Cases_on `nret > 0` >> Cases_on `bufsz > 0` >> simp[] >>
     REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                    gen_tac >> BETA_TAC,
                    irule word_kind_extend_return >> simp[],
                    irule word_kind_extend_keep >> simp[word_kind_keep_alloc_buffer]])) >>
  qx_gen_tac `rb` >> BETA_TAC >> irule word_kind_extend_bind >> simp[] >>
  gen_tac >> BETA_TAC >> irule word_kind_extend_bind >> simp[] >>
  gen_tac >> BETA_TAC >>
  Cases_on `nret > 0` >> Cases_on `rb` >> simp[] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_extend_return >> simp[vv_type_def],
                 irule word_kind_extend_keep >>
                 simp[word_kind_keep_emit_multi, word_kind_keep_store_results,
                      word_kind_keep_emit_void]])
QED

Theorem word_kind_extend_callback:
  (!e cenv ty st. expr_size e + cenv_defaults_size cenv < sz ==>
    !vv st' Q WK.
    compile_expr cenv ty e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\ R e cenv vv WK') /\
  expr_size e + cenv_defaults_size ce < sz ==>
  word_kind_extend Q (expr_child_callback sz compile_expr ce ty e) (K T)
Proof
  strip_tac >> rw[word_kind_extend_def, expr_child_callback_def] >>
  rename1 `compile_expr ce ty e st = (vv,st')` >>
  rename1 `word_kind_extension Q st WM st WM` >>
  `st.cs_next_var <= st'.cs_next_var` by metis_tac[compile_expr_grows] >>
  qpat_x_assum `word_kind_extension Q st WM st WM` mp_tac >>
  simp[word_kind_extension_def] >> strip_tac >>
  first_x_assum (qspecl_then [`e`,`ce`,`ty`,`st`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`Q`,`WM`] mp_tac) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> rename1 `word_kind_extension Q st WM st' Wout` >>
  qexists_tac `Wout` >> fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume compile_expr_word_kind_general[general_call]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (Call ann target args dflt) cs = (vv,cs')` >>
  Cases_on `target`
  >~ [`compile_expr _ _ (Call _ (IntCall _ _) _ _) _`] >- suspend "general_intcall"
  >~ [`compile_expr _ _ (Call _ (ExtCall _ _ _ _) _ _) _`] >- suspend "general_extcall"
  >~ [`compile_expr _ _ (Call _ (Send _) _ _) _`] >- suspend "general_send"
  >~ [`compile_expr _ _ (Call _ (RawCallTarget _) _ _) _`] >- suspend "general_rawcall"
  >~ [`compile_expr _ _ (Call _ (RawCallCalldataTarget _) _ _) _`] >- suspend "general_rawcalldata"
  >~ [`compile_expr _ _ (Call _ RawLog _ _) _`] >- suspend "general_rawlog"
  >~ [`compile_expr _ _ (Call _ RawRevert _ _) _`] >- suspend "general_rawrevert"
  >> suspend "general_selfdestruct"
QED

Resume compile_expr_word_kind_general[general_intcall]:
  rename1 `compile_expr cenv ty (Call ann (IntCall abstr fid) args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann (IntCall abstr fid) args dflt) + cenv_defaults_size cenv` >>
  `!ce ct child. expr_size child + cenv_defaults_size ce < sz ==>
    word_kind_extend Q (expr_child_callback sz compile_expr ce ct child) (K T)` by
    (rpt strip_tac >> irule word_kind_extend_callback >> simp[] >>
     qexists_tac `\e ce vv WK. !env. well_typed_expr env e /\
       (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK)` >>
     BETA_TAC >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `!e. MEM e args ==> expr_size e + cenv_defaults_size cenv < sz` by
    (rw[Abbr`sz`, expr_size_def] >>
     drule expr_list_member_bound >> decide_tac) >>
  `!e. MEM e (omitted_defaults cenv (nsid_to_string fid) (LENGTH args)) ==>
       expr_size e + cenv_defaults_size (cenv_without_defaults cenv (nsid_to_string fid)) < sz` by
    (rw[Abbr`sz`, expr_size_def] >> drule omitted_default_bound >> decide_tac) >>
  `word_kind_extend Q
     (compile_call (expr_child_callback sz compile_expr) cenv ann ty (IntCall abstr fid) args dflt)
     (\vv. vv_type vv = cenv.ce_func_return_type (nsid_to_string fid) /\
           !t u. vv <> StackValue t (Var u))` by
    (irule word_kind_extend_intcall_frame >> rpt strip_tac >> first_x_assum irule >> simp[]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (IntCall abstr fid) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (IntCall abstr fid) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by
    (simp[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >>
  disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[] >>
  Cases_on `fid` >>
  rw[well_typed_expr_def, expr_type_def, type_widens_to_def] >>
  metis_tac[compatible_word_type]
QED

Theorem word_kind_extension_reserved:
  word_kind_extension Q cs WK cs' WK' /\ cs.cs_next_var <= cs'.cs_next_var /\
  v NOTIN WK /\ not_fresh_at cs v ==>
  v NOTIN WK' /\ not_fresh_at cs' v
Proof
  strip_tac >> conj_tac
  >- (strip_tac >> fs[word_kind_extension_def, not_fresh_at_def] >> metis_tac[]) >>
  metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_keep_ifexp_arm:
  word_kind_keep Q WK (K T) (compile_ifexp_arm cenv rt at vv) (K (K T))
Proof
  simp[compile_ifexp_arm_def, comp_ignore_bind_def] >>
  Cases_on `is_word_type rt \/ same_memory_layout cenv at rt` >>
  simp[word_kind_keep_unwrap] >> keep_sequence_tac >>
  simp[word_kind_keep_alloc_buffer, word_kind_keep_unwrap, word_kind_keep_store_memory]
QED

Definition word_kind_reserved_def:
  word_kind_reserved WK cs xs <=>
    EVERY (\v. v NOTIN WK /\ not_fresh_at cs v) xs
End

Theorem word_kind_reserved_mono:
  word_kind_reserved WK cs xs /\ cs.cs_next_var <= cs'.cs_next_var ==>
  word_kind_reserved WK cs' xs
Proof
  rw[word_kind_reserved_def, EVERY_MEM] >> metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_keep_merge_else:
  !as_ bs.
    word_kind_keep Q WK (K T) (merge_else_edge as_ bs)
       (\xs st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME xs)))
Proof
  Induct >> Cases_on `bs` >> simp[merge_else_edge_def, comp_ignore_bind_def] >> rpt gen_tac >>
  TRY (irule word_kind_keep_return >> simp[word_kind_reserved_def]) >>
  irule word_kind_keep_bind >>
  qexists_tac `\v st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME [v]))` >>
  conj_tac
  >-
    (gen_tac >> BETA_TAC >> irule word_kind_keep_bind >>
     qexists_tac `\vs st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME [v])) /\
                           word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))` >>
     conj_tac >>
     FIRST [(gen_tac >> BETA_TAC >> irule word_kind_keep_return >>
             Cases_on `v` >> simp[word_kind_reserved_def]),
            (rw[word_kind_keep_def] >> fs[word_kind_keep_def] >>
             metis_tac[word_kind_reserved_mono])]) >>
  IF_CASES_TAC >> simp[] >>
  FIRST [irule word_kind_keep_return >> simp[word_kind_reserved_def],
    irule word_kind_keep_bind >>
    qexists_tac `\v st. v NOTIN WK /\ not_fresh_at st v` >>
    simp[word_kind_keep_fresh_var] >>
    gen_tac >> BETA_TAC >> irule word_kind_keep_bind >>
    qexists_tac `K (\st. v NOTIN WK /\ not_fresh_at st v)` >>
    simp[word_kind_keep_reserved] >>
    irule word_kind_keep_return >> simp[word_kind_reserved_def]]
QED

Theorem word_kind_keep_merge_then:
  !vs as_. word_kind_keep Q WK
    (\st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
    (merge_then_edge vs as_)
    (K (\st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))))
Proof
  Induct >> Cases_on `as_` >> simp[merge_then_edge_def, comp_ignore_bind_def] >>
  rpt gen_tac >>
  TRY (irule word_kind_keep_return >> simp[] >> NO_TAC) >>
  rename1 `merge_then_edge (hdopt::vs) (_::_)` >> Cases_on `hdopt` >>
  simp[merge_then_edge_def, comp_ignore_bind_def] >>
  TRY (first_assum ACCEPT_TAC >> NO_TAC) >>
  irule word_kind_keep_bind_under >> conj_tac
  >~ [`word_kind_keep _ _ _ (emit_inst _ _ _) _`] >-
    (irule word_kind_keep_emit_inst_under >>
     simp[word_kind_reserved_def, EVERY_MEM] >> metis_tac[not_fresh_at_mono]) >>
  gen_tac >> BETA_TAC >> rw[word_kind_keep_def] >>
  fs[word_kind_keep_def, word_kind_reserved_def, EVERY_MEM] >>
  metis_tac[not_fresh_at_mono]
QED

Definition word_kind_step_def:
  word_kind_step Q P m R <=>
    !cs v cs' WK. word_kind_extension Q cs WK cs WK /\ P WK cs /\
      m cs = (v,cs') ==>
      ?WK'. word_kind_extension Q cs WK cs' WK' /\
            cs.cs_next_var <= cs'.cs_next_var /\ R v WK' cs'
End

Theorem word_kind_step_bind:
  word_kind_step Q P m Tpost /\ (!v. word_kind_step Q (Tpost v) (f v) R) ==>
  word_kind_step Q P (comp_bind m f) R
Proof
  rw[word_kind_step_def, comp_bind_def] >>
  Cases_on `m cs` >> gvs[] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK mid WM` >>
  `word_kind_extension Q mid WM mid WM` by (fs[word_kind_extension_def] >> metis_tac[]) >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  metis_tac[word_kind_extension_trans, arithmeticTheory.LESS_EQ_TRANS]
QED

Theorem word_kind_step_keep:
  (!WK. word_kind_keep Q WK (P WK) m (\v st. R v WK st)) ==>
  word_kind_step Q P m R
Proof
  rw[word_kind_step_def, word_kind_keep_def] >> qexists_tac `WK` >> metis_tac[]
QED

Theorem word_kind_step_extend:
  word_kind_extend Q m (K T) /\
  (!cs cs' WK WK'. word_kind_extension Q cs WK cs' WK' /\
            cs.cs_next_var <= cs'.cs_next_var /\ A WK cs ==> A WK' cs') ==>
  word_kind_step Q A m (K A)
Proof
  rw[word_kind_step_def, word_kind_extend_def] >> metis_tac[]
QED

Theorem word_kind_step_reserved:
  word_kind_extend Q m (K T) ==>
  word_kind_step Q (\WK st. v NOTIN WK /\ not_fresh_at st v) m
    (K (\WK st. v NOTIN WK /\ not_fresh_at st v))
Proof
  strip_tac >> irule word_kind_step_extend >>
  simp[] >> metis_tac[word_kind_extension_reserved]
QED

Theorem word_kind_step_bind_plain:
  word_kind_step Q A m (K A) /\ (!v. word_kind_step Q A (f v) R) ==>
  word_kind_step Q A (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >> qexists_tac `K A` >> simp[]
QED

Theorem word_kind_step_return:
  (!WK cs. A WK cs ==> R v WK cs) ==>
  word_kind_step Q A (comp_return v) R
Proof
  rw[word_kind_step_def, comp_return_def] >> qexists_tac `WK` >> metis_tac[]
QED

Theorem word_kind_step_plain_extend:
  word_kind_extend Q m (K T) ==>
  word_kind_step Q (K (K T)) m (K (K (K T)))
Proof
  simp[word_kind_step_def, word_kind_extend_def]
QED

Theorem word_kind_step_fresh:
  word_kind_step Q (K (K T)) fresh_var
    (\v WK st. v NOTIN WK /\ not_fresh_at st v)
Proof
  irule word_kind_step_keep >> simp[word_kind_keep_fresh_var]
QED

Theorem word_kind_step_assign_reserved:
  word_kind_step Q (\WK st. v NOTIN WK /\ not_fresh_at st v)
    (emit_inst ASSIGN [op] [v])
    (K (\WK st. v NOTIN WK /\ not_fresh_at st v))
Proof
  irule word_kind_step_keep >> gen_tac >>
  mp_tac (Q.INST [`ctr` |-> `v`, `opc` |-> `ASSIGN`, `ops` |-> `[op]`] word_kind_keep_reserved) >>
  simp[combinTheory.K_DEF]
QED

Theorem word_kind_step_merge_else:
  word_kind_step Q (\WK st. v NOTIN WK /\ not_fresh_at st v)
    (merge_else_edge refs1 refs2)
    (\vs WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
Proof
  irule word_kind_step_keep >>
  gen_tac >> rw[word_kind_keep_def] >>
  mp_tac (Q.SPECL [`refs1`, `refs2`] word_kind_keep_merge_else)
  >> simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_step_merge_then:
  word_kind_step Q (\WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
    (merge_then_edge vs refs)
    (K (\WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))))
Proof
  irule word_kind_step_keep >> gen_tac >>
  mp_tac (Q.SPECL [`vs`,`refs`] word_kind_keep_merge_then) >> simp[combinTheory.K_DEF]
QED

Theorem word_kind_step_merge_reserved:
  word_kind_extend Q m (K T) ==>
  word_kind_step Q (\WK st. word_kind_reserved WK st xs) m
    (K (\WK st. word_kind_reserved WK st xs))
Proof
  strip_tac >> irule word_kind_step_extend >>
  simp[word_kind_reserved_def, EVERY_MEM] >> metis_tac[word_kind_extension_reserved]
QED

Theorem word_kind_step_bind_reserve:
  (!v. word_kind_step Q (\WK st. v NOTIN WK /\ not_fresh_at st v) (f v) R) ==>
  word_kind_step Q (K (K T)) (comp_bind fresh_var f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\v WK st. v NOTIN WK /\ not_fresh_at st v` >>
  simp[word_kind_step_fresh]
QED

Theorem word_kind_step_bind_merge:
  (!vs. word_kind_step Q (\WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs)))
      (f vs) R) ==>
  word_kind_step Q (\WK st. v NOTIN WK /\ not_fresh_at st v)
    (comp_bind (merge_else_edge r1 r2) f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\vs WK st. word_kind_reserved WK st (MAP THE (FILTER IS_SOME vs))` >>
  simp[word_kind_step_merge_else]
QED

val extend_keep_tac = irule word_kind_extend_keep >>
  simp[word_kind_keep_fresh_label, word_kind_keep_new_block,
       word_kind_keep_emit_inst_empty, word_kind_keep_emit_void, word_kind_keep_ifexp_arm] >>
  NO_TAC;

Theorem word_kind_extend_as_step:
  word_kind_extend Q m R <=> word_kind_step Q (K (K T)) m (\v WK st. R v)
Proof
  simp[word_kind_extend_def, word_kind_step_def]
QED

Theorem word_kind_extend_nonword_ifexp:
  ~is_word_type ann /\
  word_kind_extend Q (cfn cenv (BaseT BoolT) cond_e) (K T) /\
  word_kind_extend Q (cfn cenv ty then_e) (K T) /\
  word_kind_extend Q (cfn cenv ty else_e) (K T) ==>
  word_kind_extend Q
    (compile_expr_body cfn bfn tfn cenv ty (IfExp ann cond_e then_e else_e))
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >>
  `compile_expr_body cfn bfn tfn cenv ty (IfExp ann cond_e then_e else_e) =
    do cond <- lower_value cfn cenv (BaseT BoolT) cond_e;
       res <- fresh_var;
       tl <- fresh_label "then";
       el <- fresh_label "else";
       xl <- fresh_label "exit";
       _ <- emit_inst JNZ [cond; Label tl; Label el] [];
       _ <- new_block tl;
       tv <- cfn cenv ty then_e;
       then_op <- compile_ifexp_arm cenv ann (lowered_value_type cenv then_e) tv;
       _ <- emit_inst ASSIGN [then_op] [res];
       ml <- fresh_label "then_merge";
       _ <- emit_inst JMP [Label ml] [];
       _ <- new_block el;
       ev <- cfn cenv ty else_e;
       eo <- compile_ifexp_arm cenv ann (lowered_value_type cenv else_e) ev;
       _ <- emit_inst ASSIGN [eo] [res];
       let tr = ifexp_arm_refs cenv ann (lowered_value_type cenv then_e) tv in
       let er = ifexp_arm_refs cenv ann (lowered_value_type cenv else_e) ev in
       let n = MAX (LENGTH tr) (LENGTH er) in
       do vs <- merge_else_edge (pad_refs (Lit 0w) n tr) (pad_refs (Lit 0w) n er);
          _ <- emit_inst JMP [Label xl] [];
          _ <- new_block ml;
          _ <- merge_then_edge vs (pad_refs (Lit 0w) n tr);
          _ <- emit_void JMP [Label xl];
          _ <- new_block xl;
          comp_return (LocatedValue ann ((mk_ptr (Var res) LocMemory) with
                 ptr_refs := merged_refs (pad_refs (Lit 0w) n tr) vs))
       od
    od` by
    (simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def, comp_bind_def, comp_return_def,
          comp_ignore_bind_def, LET_THM] >>
     gen_tac >> rpt (pairarg_tac >> gvs[comp_bind_def, comp_ignore_bind_def, comp_return_def])) >>
  pop_assum SUBST1_TAC >>
  simp[word_kind_extend_as_step, LET_THM] >>
  irule word_kind_step_bind_plain >> conj_tac
  >~ [`word_kind_step _ _ (lower_value _ _ _ _) _`] >-
    (irule word_kind_step_plain_extend >> irule word_kind_extend_lower_value >> simp[]) >>
  gen_tac >> BETA_TAC >> irule word_kind_step_bind_reserve >>
  gen_tac >> BETA_TAC >>
  REPEAT (FIRST [irule word_kind_step_bind_merge,
                 irule word_kind_step_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_step_assign_reserved,
                 irule word_kind_step_reserved >> (FIRST [first_assum ACCEPT_TAC, extend_keep_tac]),
                 irule word_kind_step_merge_then,
                 irule word_kind_step_merge_reserved >> extend_keep_tac,
                 irule word_kind_step_return >> simp[]])
QED

Resume compile_expr_word_kind_general[general_ifexp]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (IfExp ann cond_e then_e else_e) cs = (vv,cs')` >>
  Cases_on `is_word_type ann`
  >- suspend "general_ifexp_word" >>
  qabbrev_tac `sz = expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv` >>
  `!ce ct child. expr_size child + cenv_defaults_size ce < sz ==>
    word_kind_extend Q (expr_child_callback sz compile_expr ce ct child) (K T)` by
    (rpt strip_tac >> irule word_kind_extend_callback >> simp[] >>
     qexists_tac `\e ce vv WK. !env. well_typed_expr env e /\
       (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK)` >>
     BETA_TAC >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `!e. MEM e [cond_e;then_e;else_e] ==> expr_size e + cenv_defaults_size cenv < sz` by
    (rw[Abbr`sz`, expr_size_def] >> simp[]) >>
  `!bfn tfn. word_kind_extend Q
     (compile_expr_body (expr_child_callback sz compile_expr) bfn tfn
          cenv ty (IfExp ann cond_e then_e else_e))
     (\vv. ?p. vv = LocatedValue ann p)` by
    (rpt gen_tac >> irule word_kind_extend_nonword_ifexp >>
     simp[] >> rpt conj_tac >> first_x_assum irule >> simp[]) >>
  qpat_x_assum `compile_expr cenv ty (IfExp ann cond_e then_e else_e) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), Abbr`sz`] >>
  strip_tac >>
  `word_kind_extension Q cs WK cs WK` by
    (simp[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `!bfn tfn. word_kind_extend Q _ _` mp_tac >>
  simp[word_kind_extend_def] >>
  disch_then (qspecl_then
    [`builtin_child_callback (expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv)
        compile_builtin_dispatch`,
     `type_child_callback (expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv)
        compile_type_builtin_dispatch`,
     `cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >>
  qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >> simp[] >> strip_tac >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> simp[expr_type_def]
QED

Definition word_kind_operand_def:
  word_kind_operand WK op <=> !v. op = Var v ==> v IN WK
End

Theorem word_kind_operand_mono:
  WK SUBSET WK' /\ word_kind_operand WK op ==> word_kind_operand WK' op
Proof
  rw[word_kind_operand_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem word_kind_step_conseq:
  word_kind_step Q P m R /\
  (!WK st. A WK st ==> P WK st) /\
  (!v WK st. R v WK st ==> post v WK st) ==>
  word_kind_step Q A m post
Proof
  rw[word_kind_step_def] >> metis_tac[]
QED

Theorem word_kind_step_emit_word:
  opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\
  (!WK st. A WK st /\ is_pointer_preserving_op opc ==>
    !u. MEM (Var u) ops ==> u IN WK) ==>
  word_kind_step Q A (emit_op opc ops) (\r WK st. word_kind_operand WK r)
Proof
  rw[word_kind_step_def] >>
  rename1 `emit_op opc ops cs = (v,cs')` >>
  `?Wout. word_kind_extension Q cs WK cs' Wout /\
     (!u. v = Var u ==> u IN Wout)` by
    (irule word_kind_extension_emit_op_add >> fs[word_kind_extension_def] >>
     conj_tac >- metis_tac[] >>
     qexistsl_tac [`opc`,`ops`] >> simp[] >> metis_tac[]) >>
  qexists_tac `Wout` >>
  simp[word_kind_operand_def] >>
  metis_tac[ci_mono_emit_op, ci_mono_def, pairTheory.SND]
QED

Theorem word_kind_step_keep_under:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) ==>
  word_kind_step Q (\WK st. A WK) m (K (\WK st. A WK))
Proof
  strip_tac >> irule word_kind_step_keep >> gen_tac >>
  simp[word_kind_keep_def] >> fs[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_step_bind_word:
  word_kind_step Q A m (\v WK st. word_kind_operand WK v) /\
  (!v. word_kind_step Q (\WK st. word_kind_operand WK v) (f v) R) ==>
  word_kind_step Q A (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\v WK st. word_kind_operand WK v` >> simp[]
QED

Theorem word_kind_keep_int_clamp:
  word_kind_keep Q WK (K T) (compile_int_clamp sg nb v) (\r st. r = v)
Proof
  Cases_on `sg` >> simp[compile_int_clamp_def, LET_THM, comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_keep_bind >> qexists_tac `K (K T)` >> conj_tac,
                 gen_tac >> simp[],
                 keep_atoms,
                 irule word_kind_keep_return >> simp[]]) >>
  simp[word_kind_keep_emit_op, word_kind_keep_emit_void]
QED

Theorem word_kind_step_int_clamp:
  word_kind_step Q (\WK st. A WK) (compile_int_clamp sg nb v)
    (\r WK st. r = v /\ A WK)
Proof
  irule word_kind_step_keep >> gen_tac >>
  mp_tac word_kind_keep_int_clamp >>
  simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_load_bytestring:
  word_kind_keep Q WK (K T) (load_bytestring_as_word v opc) (K (K T))
Proof
  Cases_on `opc = SAR` >> simp[load_bytestring_as_word_def] >>
  keep_sequence_tac
QED

Theorem word_kind_step_emit_post:
  opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\
  (!WK st. A WK st /\ is_pointer_preserving_op opc ==>
    !u. MEM (Var u) ops ==> u IN WK) /\
  (!r WK st. word_kind_operand WK r ==> R r WK st) ==>
  word_kind_step Q A (emit_op opc ops) R
Proof
  strip_tac >> irule word_kind_step_conseq >>
  qexistsl_tac [`A`, `\r WK st. word_kind_operand WK r`] >>
  simp[] >> metis_tac[word_kind_step_emit_word]
QED

Theorem word_kind_step_clamp_post:
  (!WK st. A WK ==> R v WK st) ==>
  word_kind_step Q (\WK st. A WK) (compile_int_clamp sg nb v) R
Proof
  strip_tac >> irule word_kind_step_conseq >>
  qexistsl_tac [`\WK st. A WK`, `\r WK st. r = v /\ A WK`] >>
  simp[word_kind_step_int_clamp]
QED

val word_step_keep_tac =
  ho_match_mp_tac word_kind_step_keep_under >>
  simp[word_kind_keep_emit_op, word_kind_keep_emit_void,
       word_kind_keep_return_plain, word_kind_keep_load_bytestring] >> NO_TAC;

Theorem word_kind_step_load_bytestring:
  (opc = SAR \/ opc = SHR) ==>
  word_kind_step Q (\WK st. T) (load_bytestring_as_word v opc)
    (\p WK st. word_kind_operand WK (FST p))
Proof
  strip_tac >> gvs[load_bytestring_as_word_def] >>
  REPEAT (FIRST [
    (irule word_kind_step_bind_word >> conj_tac >>
     FIRST [irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def],
            gen_tac >> simp[] >> irule word_kind_step_return >> simp[]] >> NO_TAC),
    irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> simp[],
    word_step_keep_tac])
QED

Theorem word_kind_step_bind_pair_word:
  word_kind_step Q A m (\p WK st. word_kind_operand WK (FST p)) /\
  (!p. word_kind_step Q (\WK st. word_kind_operand WK (FST p)) (f p) R) ==>
  word_kind_step Q A (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\p WK st. word_kind_operand WK (FST p)` >> simp[]
QED

val word_result_tac = FIRST [
  ho_match_mp_tac word_kind_step_emit_post >> simp[is_pointer_preserving_op_def] >> NO_TAC,
  ho_match_mp_tac word_kind_step_clamp_post >> simp[] >> NO_TAC,
  irule word_kind_step_return >> simp[] >> NO_TAC];

val word_tail_tac = REPEAT (FIRST [
  irule word_kind_step_bind_plain >> conj_tac,
  gen_tac >> simp[],
  IF_CASES_TAC >> simp[],
  word_step_keep_tac, word_result_tac]);

Theorem word_kind_step_convert:
  word_kind_step Q (\WK st. T) (compile_type_convert v conv)
    (\r WK st. word_kind_operand WK r \/
     (r = v /\ ~(?sg n in_n d lo hi m.
       MEM conv [ConvBytestringToBool; ConvBytestringToInt sg n in_n;
                 ConvBytestringToDecimal d lo hi in_n; ConvBytestringToBytesM m])))
Proof
  Cases_on `conv` >> simp[compile_type_convert_def, LET_THM, comp_ignore_bind_def] >>
  REPEAT (FIRST [
    IF_CASES_TAC >> simp[],
    (irule word_kind_step_bind_word >> conj_tac >>
      FIRST [
        irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def] >> NO_TAC,
        gen_tac >> simp[] >> word_tail_tac >> NO_TAC] >> NO_TAC),
    (irule word_kind_step_bind_pair_word >> conj_tac >>
      FIRST [
        irule word_kind_step_load_bytestring >> simp[] >> NO_TAC,
        qx_gen_tac `p` >> Cases_on `p` >> simp[] >> word_tail_tac >> NO_TAC] >> NO_TAC),
    irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> simp[],
    word_step_keep_tac, word_result_tac])
QED


Theorem word_kind_step_unwrap:
  word_kind_step Q
    (\WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
    (unwrap_value cenv vv) (\op WK st. P ==> word_kind_operand WK op)
Proof
  Cases_on `P`
  >- (Cases_on `vv` >> simp[vv_type_def, unwrap_value_def] >>
      rw[word_kind_step_def, comp_return_def, word_kind_operand_def] >-
        metis_tac[] >>
      rename1 `compile_ptr_load _ _ _ _ cs = (r,cs')` >>
      `?Wout. word_kind_extension Q cs WK cs' Wout /\
          (!u. r = Var u ==> u IN Wout)` by
        (irule compile_ptr_load_word_kind >> fs[word_kind_extension_def] >> metis_tac[]) >>
      qexists_tac `Wout` >> simp[] >>
      metis_tac[ci_mono_compile_ptr_load, ci_mono_def, pairTheory.SND]) >>
  simp[] >> irule word_kind_step_keep >>
  simp[SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_keep_unwrap]
QED

Theorem word_kind_step_convert_word:
  word_kind_step Q
    (\WK st. P ==> well_formed_type tenv src /\ valid_conversion src dst /\
         is_word_type dst /\ (is_word_type src ==> word_kind_operand WK v))
    (compile_type_convert v
      (case dst of FlagT nsid => ConvToFlag (ce.ce_flag_n_members (nsid_to_string nsid))
                 | _ => mk_convert_op src dst))
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  rw[word_kind_step_def] >>
  rename1 `compile_type_convert _ _ cs = (r,cs')` >>
  qpat_x_assum `compile_type_convert _ _ _ = _` mp_tac >>
  qabbrev_tac `conv = case dst of
         FlagT nsid => ConvToFlag (ce.ce_flag_n_members (nsid_to_string nsid))
       | _ => mk_convert_op src dst` >>
  strip_tac >>
  mp_tac (Q.INST [`v` |-> `v`, `conv` |-> `conv`] word_kind_step_convert) >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then [`cs`,`r`,`cs'`,`WK`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `Wout` (CONJUNCTS_THEN ASSUME_TAC)) >>
  qexists_tac `Wout` >> simp[] >> strip_tac >>
  Cases_on `word_kind_operand Wout r` >> gvs[] >>
  Cases_on `is_word_type src` >-
    (fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono]) >>
  `is_bytestring_type src` by metis_tac[valid_conversion_nonword_source] >>
  drule_all mk_convert_op_bytestring_word >> strip_tac >>
  Cases_on `dst` >> gvs[Abbr`conv`] >> fs[mk_convert_op_def]
QED

Theorem word_kind_keep_widen_copy:
  word_kind_keep Q WK (K T) (compile_bytestring_widen_copy dst v src) (K (K T))
Proof
  simp[compile_bytestring_widen_copy_def, comp_ignore_bind_def] >> keep_plain_tac >>
  simp[word_kind_keep_alloc_buffer, word_kind_keep_copy_memory]
QED


Theorem word_kind_step_convert_stack:
  (P ==> well_formed_type tenv src /\ valid_conversion src dst /\
         is_word_type dst /\ is_word_type ann) ==>
  word_kind_step Q (\WK st. P /\ is_word_type src ==> word_kind_operand WK v)
    (\st. as_stack_val ann (compile_type_convert v
      (case dst of FlagT nsid => ConvToFlag (ce.ce_flag_n_members (nsid_to_string nsid))
                 | _ => mk_convert_op src dst) st))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  rw[word_kind_step_def, as_stack_val_def] >>
  rename1 `as_stack_val ann (compile_type_convert _ _ cs) = (_,cs')` >>
  Cases_on `compile_type_convert v (case dst of FlagT nsid => ConvToFlag (ce.ce_flag_n_members (nsid_to_string nsid)) | _ => mk_convert_op src dst) cs` >>
  rename1 `compile_type_convert _ _ _ = (op,sout)` >> gvs[as_stack_val_def, vv_type_def] >>
  mp_tac (Q.INST [`P` |-> `P`, `tenv` |-> `tenv`, `src` |-> `src`,
                   `dst` |-> `dst`, `ce` |-> `ce`, `v` |-> `v`]
     word_kind_step_convert_word) >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then [`cs`,`op`,`cs'`,`WK`] mp_tac) >>
  simp[word_kind_operand_def]
QED


Theorem word_kind_step_convert_tail:
  (P ==> well_formed_type tenv (expr_type e) /\ valid_conversion (expr_type e) ret_ty /\
         is_word_type ret_ty /\ is_word_type ann) ==>
  word_kind_step Q (\WK st. P /\ is_word_type (expr_type e) ==> word_kind_operand WK v)
    (\st. if is_bytestring_type (expr_type e) /\ is_word_type ret_ty /\
             (lowered_value_type cenv e = BaseT (BytesT (Dynamic 0)) \/
              lowered_value_type cenv e = BaseT (StringT 0))
          then (StackValue ann (Lit 0w), st)
          else if is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty /\
             type_memory_bytes cenv (lowered_value_type cenv e) < type_memory_bytes cenv ret_ty
          then as_ptr_val ann LocMemory (compile_bytestring_widen_copy
                 (type_memory_bytes cenv ret_ty) v (type_memory_bytes cenv (lowered_value_type cenv e)) st)
          else if is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty
          then (let (p, st2) = compile_type_convert v (mk_convert_op (expr_type e) ret_ty) st in
                (LocatedValue ann ((mk_ptr p LocMemory) with ptr_refs := memory_refs src_vv), st2))
          else as_stack_val ann (compile_type_convert v
                (case ret_ty of FlagT nsid => ConvToFlag (cenv.ce_flag_n_members (nsid_to_string nsid))
                 | _ => mk_convert_op (expr_type e) ret_ty) st))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
          (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >> Cases_on `is_bytestring_type (expr_type e) /\ is_word_type ret_ty /\ (lowered_value_type cenv e = BaseT (BytesT (Dynamic 0)) \/ lowered_value_type cenv e = BaseT (StringT 0))` >> simp[]
  >- (rw[word_kind_step_def, vv_type_def] >> qexists_tac `WK` >> simp[]) >>
  Cases_on `is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty /\ type_memory_bytes cenv (lowered_value_type cenv e) < type_memory_bytes cenv ret_ty` >> simp[]
  >- (`~P` by metis_tac[is_bytestring_word_type] >>
      rw[word_kind_step_def] >>
      rename1 `as_ptr_val _ _ (compile_bytestring_widen_copy _ _ _ cs) = (_,cs')` >>
      Cases_on `compile_bytestring_widen_copy (type_memory_bytes cenv ret_ty) v (type_memory_bytes cenv (lowered_value_type cenv e)) cs` >>
      gvs[as_ptr_val_def] >>
      qexists_tac `WK` >>
      mp_tac (Q.INST [`dst` |-> `type_memory_bytes cenv ret_ty`, `src` |-> `type_memory_bytes cenv (lowered_value_type cenv e)`, `v` |-> `v`] word_kind_keep_widen_copy) >>
      simp[word_kind_keep_def] >> metis_tac[]) >>
  Cases_on `is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty` >> simp[]
  >- (`~P` by metis_tac[is_bytestring_word_type] >>
      rw[word_kind_step_def] >> pairarg_tac >> gvs[] >>
      mp_tac (Q.INST [`conv` |-> `mk_convert_op (expr_type e) ret_ty`, `v` |-> `v`] word_kind_step_convert) >>
      simp[word_kind_step_def] >> metis_tac[]) >>
  irule word_kind_step_convert_stack >> metis_tac[]
QED


Theorem word_kind_step_callback:
  (expr_size e + cenv_defaults_size ce < sz ==>
     word_kind_step Q (\WK st. T) (compile_expr ce ty e) R) /\
  (!WK st. R (StackValue (expr_type e) (Lit 0w)) WK st) ==>
  word_kind_step Q (\WK st. T) (expr_child_callback sz compile_expr ce ty e) R
Proof
  strip_tac >> Cases_on `expr_size e + cenv_defaults_size ce < sz` >>
  fs[word_kind_step_def, expr_child_callback_def] >> rpt strip_tac >>
  qpat_x_assum `invalid_expr_call _ _ = _` mp_tac >>
  simp[invalid_expr_call_def] >> pairarg_tac >> gvs[] >>
  strip_tac >> gvs[] >> qexists_tac `WK` >> simp[] >>
  mp_tac (Q.INST [`opc` |-> `INVALID`, `ops` |-> `[]`] word_kind_keep_emit_inst_empty) >>
  simp[word_kind_keep_def] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_type_builtin]:
  rpt strip_tac >> Cases_on `tb`
  >~ [`compile_type_builtin_dispatch _ _ _ Convert _ _ _ = _`] >- suspend "general_convert"
  >> suspend "general_other_type_builtin"
QED

Resume compile_expr_word_kind_general[general_convert]:
  qabbrev_tac `P = ?env. well_typed_expr env (TypeBuiltin ann Convert ret_ty args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  qabbrev_tac `e = HD args` >>
  `?tenv. P ==> well_formed_type tenv (expr_type e) /\
      valid_conversion (expr_type e) ret_ty /\ is_word_type ret_ty /\ is_word_type ann` by
    (Cases_on `P` >> fs[markerTheory.Abbrev_def] >-
      (drule typed_convert_child >> strip_tac >> gvs[] >>
       qexists_tac `env.type_defs` >>
       `well_formed_type env.type_defs (expr_type arg)` by metis_tac[well_typed_expr_type_well_formed] >>
       fs[well_typed_expr_def, type_builtin_result_ok_def, well_typed_type_builtin_args_def]) >>
     simp[]) >>
  `word_kind_step Q (\WK st. T)
      (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv (expr_type e) e)
      (\vv WK st. P /\ is_word_type (expr_type e) ==>
          is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_callback >> simp[vv_type_def] >> strip_tac >>
     rw[word_kind_step_def] >>
     rename1 `word_kind_extension Q st Wentry st Wentry` >>
     qpat_x_assum `!e ce ty cs. _` (qspecl_then [`e`,`cenv`,`expr_type e`,`st`] mp_tac) >>
     simp[] >> disch_then (qspecl_then [`Q`,`Wentry`] mp_tac) >>
     simp[] >> impl_tac >- (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then (qx_choose_then `Wout` strip_assume_tac) >> qexists_tac `Wout` >> simp[] >> conj_tac
     >- metis_tac[compile_expr_grows] >>
     fs[Abbr`P`] >> strip_tac >>
     drule typed_convert_child >> strip_tac >> gvs[Abbr`e`] >> metis_tac[]) >>
  `compile_type_builtin_dispatch cenv ann ty Convert ret_ty args =
    comp_bind (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv (expr_type e) e)
       (\src_vv. comp_bind (unwrap_value cenv src_vv)
       (\v st. if is_bytestring_type (expr_type e) /\ is_word_type ret_ty /\
             (lowered_value_type cenv e = BaseT (BytesT (Dynamic 0)) \/
              lowered_value_type cenv e = BaseT (StringT 0))
          then (StackValue ann (Lit 0w), st)
          else if is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty /\
             type_memory_bytes cenv (lowered_value_type cenv e) < type_memory_bytes cenv ret_ty
          then as_ptr_val ann LocMemory (compile_bytestring_widen_copy
                 (type_memory_bytes cenv ret_ty) v (type_memory_bytes cenv (lowered_value_type cenv e)) st)
          else if is_bytestring_type (expr_type e) /\ is_bytestring_type ret_ty
          then (let (p, st2) = compile_type_convert v (mk_convert_op (expr_type e) ret_ty) st in
                (LocatedValue ann ((mk_ptr p LocMemory) with ptr_refs := memory_refs src_vv), st2))
          else as_stack_val ann (compile_type_convert v
                (case ret_ty of FlagT nsid => ConvToFlag (cenv.ce_flag_n_members (nsid_to_string nsid))
                 | _ => mk_convert_op (expr_type e) ret_ty) st)))` by
    (simp[FUN_EQ_THM] >> gen_tac >> ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, LET_THM, comp_bind_def, Abbr`e`] >>
     rpt (pairarg_tac >> gvs[]) >> Cases_on `ret_ty` >> simp[]) >>
  `word_kind_step Q (\WK st. T) (compile_type_builtin_dispatch cenv ann ty Convert ret_ty args)
      (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (pop_assum SUBST1_TAC >> irule word_kind_step_bind >>
     qexists_tac `\vv WK st. P /\ is_word_type (expr_type e) ==>
          is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK)` >>
     simp[] >> gen_tac >> irule word_kind_step_bind >>
     qexists_tac `\v WK st. P /\ is_word_type (expr_type e) ==> word_kind_operand WK v` >>
     simp[word_kind_step_unwrap] >> gen_tac >> irule (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_convert_tail) >> metis_tac[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_type_builtin_dispatch _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (fs[] >> first_assum ACCEPT_TAC) >> strip_tac >> qexists_tac `WK'` >> simp[] >>
  fs[Abbr`P`] >> metis_tac[]
QED

Theorem word_kind_step_callback_word:
  (!e cenv ty st. expr_size e + cenv_defaults_size cenv < sz ==>
    !vv st' Q WK.
    compile_expr cenv ty e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
              well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
              cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (P ==> ?env. well_typed_expr env e /\
      (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
      (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
        ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type (expr_type e)) ==>
  word_kind_step Q (\WK st. T) (expr_child_callback sz compile_expr ce ty e)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >> irule word_kind_step_callback >> simp[vv_type_def] >>
  conj_tac
  >~ [`P ==> is_word_type (expr_type e)`] >- metis_tac[] >>
  strip_tac >> rw[word_kind_step_def] >>
  rename1 `word_kind_extension Q st Wentry st Wentry` >>
  rename1 `compile_expr ce ty e st = (child,mid)` >>
  qpat_x_assum `!e ce ty cs. _` (qspecl_then [`e`,`ce`,`ty`,`st`] mp_tac) >>
  simp[] >> disch_then (qspecl_then [`Q`,`Wentry`] mp_tac) >>
  simp[] >> impl_tac >- (fs[word_kind_extension_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `Wout` strip_assume_tac) >> qexists_tac `Wout` >> simp[] >>
  metis_tac[compile_expr_grows]
QED

Theorem word_kind_step_lower_value:
  word_kind_step Q (\WK st. T) (cfn ce ty e)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK)) ==>
  word_kind_step Q (\WK st. T) (lower_value cfn ce ty e)
    (\op WK st. P ==> word_kind_operand WK op)
Proof
  strip_tac >> simp[lower_value_def] >> irule word_kind_step_bind >>
  qexists_tac `\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK)` >> simp[word_kind_step_unwrap]
QED

Resume compile_expr_word_kind_general[general_builtin]:
  rpt strip_tac >> Cases_on `bi`
  >~ [`compile_builtin_dispatch _ _ _ NamedConst _ _ = _`] >- suspend "general_namedconst"
  >~ [`compile_builtin_dispatch _ _ _ (AsWeiValue _) _ _ = _`] >- suspend "general_asweivalue"
  >~ [`compile_builtin_dispatch _ _ _ (BoolChain _ _) _ _ = _`] >- suspend "general_boolchain"
  >~ [`compile_builtin_dispatch _ _ _ (Bop _) _ _ = _`] >- suspend "general_bop"
  >> suspend "general_other_builtin"
QED

Resume compile_expr_word_kind_general[general_namedconst]:
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann NamedConst args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `word_kind_step Q (\WK st. T) (lower_value (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv ty (HD args))
        (\op WK st. P ==> word_kind_operand WK op)` by
    (irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >-
       (simp[] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     simp[Abbr`P`, well_typed_expr_def, well_typed_builtin_app_def] >>
     Cases_on `args` >> simp[] >> rename1 `head::rest` >> Cases_on `rest` >> simp[well_typed_expr_def] >> metis_tac[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty NamedConst args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  Cases_on `lower_value (expr_child_callback (cenv_defaults_size cenv + list_size expr_size args) compile_expr) cenv ty (HD args) cs` >>
  rename1 `lower_value _ _ _ _ _ = (op,mid)` >>
  simp[] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (lower_value _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`op`,`mid`,`WK`] mp_tac) >>
  simp[] >> disch_then (qx_choose_then `Wout` (CONJUNCTS_THEN ASSUME_TAC)) >> qexists_tac `Wout` >>
  Cases_on `is_word_type ann` >> Cases_on `op` >>
  gvs[as_stack_val_def, as_ptr_val_def, vv_type_def, word_kind_operand_def, Abbr`P`] >> metis_tac[]
QED


Theorem word_kind_step_wei_int:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
      (compile_as_wei_value_int v scale signed)
      (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `scale = 1` >> Cases_on `signed` >>
  simp[compile_as_wei_value_int_def, comp_ignore_bind_def] >>
  REPEAT (FIRST [
    (irule word_kind_step_bind_word >> conj_tac >>
     FIRST [irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def],
            gen_tac >> simp[] >> word_tail_tac] >> NO_TAC),
    irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> simp[], word_step_keep_tac, word_result_tac])
QED

Theorem word_kind_step_wei_decimal:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
      (compile_as_wei_value_decimal v scale divisor)
      (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `scale = 1` >> simp[compile_as_wei_value_decimal_def, comp_ignore_bind_def] >>
  word_tail_tac
QED


Theorem word_kind_step_stack_val:
  word_kind_step Q A m (\op WK st. P ==> word_kind_operand WK op) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q A (\st. as_stack_val ann (m st))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  rw[word_kind_step_def] >>
  rename1 `as_stack_val ann (m cs) = (_,cs')` >>
  Cases_on `m cs` >> rename1 `m cs = (op,mid)` >> gvs[as_stack_val_def, vv_type_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q cs WK cs' Wout` >>
  qexists_tac `Wout` >> fs[word_kind_operand_def] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_asweivalue]:
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann (AsWeiValue d) args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `word_kind_step Q (\WK st. T) (lower_value (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv (expr_type (HD args)) (HD args))
        (\op WK st. P ==> word_kind_operand WK op)` by
    (irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (simp[] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     simp[Abbr`P`, well_typed_expr_def, well_typed_builtin_app_def] >>
     Cases_on `args` >> simp[] >> rename1 `head::rest` >> Cases_on `rest` >>
     simp[well_typed_expr_def, is_uint_type_def] >>
     strip_tac >> qexists_tac `env` >> simp[] >> metis_tac[is_word_type_def]) >>
  `compile_builtin_dispatch cenv ann ty (AsWeiValue d) args =
      comp_bind (lower_value (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv (expr_type (HD args)) (HD args))
      (\v st. as_stack_val ann
        ((if is_decimal_type (expr_type (HD args))
          then compile_as_wei_value_decimal v (denomination_multiplier d) (decimal_divisor (expr_type (HD args)))
          else compile_as_wei_value_int v (denomination_multiplier d) (is_signed_type (expr_type (HD args)))) st))` by
    (simp[FUN_EQ_THM] >> gen_tac >> ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
     simp[compile_builtin_dispatch_body_def, LET_THM, comp_bind_def] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> rpt (pairarg_tac >> gvs[]) >> IF_CASES_TAC >> simp[]) >>
  `word_kind_step Q (\WK st. T) (compile_builtin_dispatch cenv ann ty (AsWeiValue d) args)
      (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (pop_assum SUBST1_TAC >> irule word_kind_step_bind >>
     qexists_tac `\op WK st. P ==> word_kind_operand WK op` >> simp[] >> gen_tac >>
     irule word_kind_step_stack_val >> conj_tac >- (fs[Abbr`P`] >> metis_tac[]) >>
     Cases_on `is_decimal_type (expr_type (HD args))` >> simp[word_kind_step_wei_int, word_kind_step_wei_decimal]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (fs[] >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexists_tac `WK'` >> simp[] >> fs[Abbr`P`] >> metis_tac[]
QED

Theorem word_kind_step_fresh_tracked:
  word_kind_step Q (\WK st. T) fresh_var
    (\v WK st. not_fresh_at st v /\ (v IN WK <=> P))
Proof
  Cases_on `P`
  >- (rw[word_kind_step_def, fresh_var_def] >>
      rename1 `word_kind_extension Q cs WK cs WK` >>
      `!i. MEM i (state_insts cs) ==> ~MEM ("%" ++ toString cs.cs_next_var) i.inst_outputs` by
        (rpt strip_tac >> fs[word_kind_extension_def] >>
         first_x_assum drule_all >> simp[not_fresh_at_def] >> metis_tac[]) >>
      `word_kind_closed Q (state_insts cs) (("%" ++ toString cs.cs_next_var) INSERT WK)` by
        (rw[word_kind_closed_def] >> fs[word_kind_extension_def, word_kind_closed_def] >> metis_tac[]) >>
      qexists_tac `("%" ++ toString cs.cs_next_var) INSERT WK` >>
      `state_insts (cs with cs_next_var := cs.cs_next_var + 1) = state_insts cs` by
        simp[state_insts_def, all_blocks_def] >>
      fs[word_kind_extension_def, SUBSET_DEF, not_fresh_at_def, ASCIInumbersTheory.toString_11] >>
      rpt conj_tac >> rpt strip_tac >> gvs[] >>
      `cs.cs_next_var <= n` by decide_tac >> metis_tac[]) >>
  mp_tac word_kind_step_fresh >> simp[word_kind_step_def] >> metis_tac[]
QED

Theorem word_kind_step_track:
  word_kind_step Q (\WK st. T) m R ==>
  word_kind_step Q (\WK st. not_fresh_at st x /\ (x IN WK <=> P)) m
    (\v WK st. R v WK st /\ not_fresh_at st x /\ (x IN WK <=> P))
Proof
  rw[word_kind_step_def] >> first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q st WK st' Wout` >> qexists_tac `Wout` >> simp[] >>
  conj_tac >- metis_tac[not_fresh_at_mono] >>
  Cases_on `x IN WK` >> simp[]
  >- (fs[word_kind_extension_def, SUBSET_DEF] >> metis_tac[]) >>
  metis_tac[word_kind_extension_reserved]
QED

Theorem word_kind_step_assign_tracked:
  word_kind_step Q
    (\WK st. not_fresh_at st x /\ (x IN WK <=> P) /\
      (P ==> word_kind_operand WK op))
    (emit_inst ASSIGN [op] [x])
    (\v WK st. not_fresh_at st x /\ (x IN WK <=> P))
Proof
  rw[word_kind_step_def, emit_inst_def, comp_bind_def, fresh_id_def, emit_def] >>
  qexists_tac `WK` >>
  fs[word_kind_extension_def, word_kind_closed_def, state_insts_def, all_blocks_def,
     MAP_APPEND, FLAT_APPEND, mk_inst_def, word_kind_operand_def, is_pointer_preserving_op_def, not_fresh_at_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem word_kind_step_keep_tracked:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) ==>
  word_kind_step Q (\WK st. not_fresh_at st x /\ (x IN WK <=> P)) m
    (\v WK st. not_fresh_at st x /\ (x IN WK <=> P))
Proof
  rw[word_kind_step_def] >> qexists_tac `WK` >>
  fs[word_kind_keep_def] >> metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_step_bind_tracked_word:
  word_kind_step Q (\WK st. T) m (\op WK st. P ==> word_kind_operand WK op) /\
  (!op. word_kind_step Q
       (\WK st. (P ==> word_kind_operand WK op) /\ not_fresh_at st x /\ (x IN WK <=> P))
       (f op) R) ==>
  word_kind_step Q (\WK st. not_fresh_at st x /\ (x IN WK <=> P)) (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\op WK st. (P ==> word_kind_operand WK op) /\ not_fresh_at st x /\ (x IN WK <=> P)` >>
  simp[] >> ho_match_mp_tac word_kind_step_track >> simp[]
QED

Theorem word_kind_step_chain:
  (!e. MEM e es ==> word_kind_step Q (\WK st. T) (lower_value cfn ce (BaseT BoolT) e)
                    (\op WK st. P ==> word_kind_operand WK op)) ==>
  word_kind_step Q (\WK st. not_fresh_at st result /\ (result IN WK <=> P))
    (compile_bool_chain_ops cfn ce is_and result exit es)
    (\u WK st. not_fresh_at st result /\ (result IN WK <=> P))
Proof
  Induct_on `es` >- simp[compile_bool_chain_ops_def, word_kind_step_return] >>
  qx_gen_tac `head` >> Cases_on `es` >> simp[Once compile_bool_chain_ops_def, comp_ignore_bind_def]
  >- (strip_tac >> irule word_kind_step_bind_tracked_word >> simp[] >> gen_tac >>
      irule word_kind_step_bind >>
      qexists_tac `\u WK st. not_fresh_at st result /\ (result IN WK <=> P)` >>
      simp[] >> conj_tac
      >- simp[word_kind_step_keep_tracked, word_kind_keep_emit_inst_empty] >>
      mp_tac (Q.INST [`x` |-> `result`, `op` |-> `op`] word_kind_step_assign_tracked) >>
      simp[word_kind_step_def] >> metis_tac[]) >>
  rpt strip_tac >> irule word_kind_step_bind_tracked_word >> simp[] >>
  gen_tac >> irule word_kind_step_conseq >>
  qexistsl_tac [`\WK st. not_fresh_at st result /\ (result IN WK <=> P)`,
                 `\u WK st. not_fresh_at st result /\ (result IN WK <=> P)`] >> simp[] >>
  Cases_on `is_and` >> simp[comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_step_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,
                 (irule word_kind_step_keep_tracked >>
                  simp[word_kind_keep_emit_inst_empty, word_kind_keep_fresh_label,
                       word_kind_keep_new_block, word_kind_keep_return_plain] >> NO_TAC),
                 (mp_tac (Q.INST [`op` |-> `Lit 0w`] word_kind_step_assign_tracked) >>
                  simp[word_kind_operand_def] >> NO_TAC),
                 (mp_tac (Q.INST [`op` |-> `Lit 1w`] word_kind_step_assign_tracked) >>
                  simp[word_kind_operand_def] >> NO_TAC),
                 first_assum irule >> simp[]]) >>
  simp[combinTheory.K_DEF] >>
  FIRST [irule word_kind_step_keep_tracked >>
         simp[word_kind_keep_emit_inst_empty, word_kind_keep_fresh_label, word_kind_keep_new_block, word_kind_keep_return_plain] >> NO_TAC,
         mp_tac (Q.INST [`op` |-> `Lit 0w`, `x` |-> `result`] word_kind_step_assign_tracked) >> simp[word_kind_operand_def] >> NO_TAC,
         mp_tac (Q.INST [`op` |-> `Lit 1w`, `x` |-> `result`] word_kind_step_assign_tracked) >> simp[word_kind_operand_def] >> NO_TAC,
         metis_tac[]]
QED

Theorem word_kind_bool_chain_typed:
  !k e. well_typed_expr env e /\ is_word_type (expr_type e) ==>
    EVERY (\x. well_typed_expr env x /\ is_word_type (expr_type x)) (bool_chain_operands is_and k e)
Proof
  Induct >- simp[bool_chain_operands_def] >> gen_tac >> strip_tac >>
  Cases_on `e` >> simp[bool_chain_operands_def] >>
  gvs[well_typed_expr_def, expr_type_def] >>
  Cases_on `is_and` >> simp[] >> IF_CASES_TAC >> gvs[] >>
  simp[well_typed_expr_def, expr_type_def, is_word_type_def] >>
  first_x_assum irule >> metis_tac[type_widens_to_word]
QED

Theorem word_kind_step_bind_fresh_tracked:
  (!v. word_kind_step Q (\WK st. not_fresh_at st v /\ (v IN WK <=> P)) (f v) R) ==>
  word_kind_step Q (\WK st. T) (comp_bind fresh_var f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\v WK st. not_fresh_at st v /\ (v IN WK <=> P)` >> simp[word_kind_step_fresh_tracked]
QED

Theorem word_kind_step_bool_dispatch:
  (!e. MEM e (bool_chain_operands is_and (n - 1) (HD args)) ==>
        word_kind_step Q (\WK st. T) (lower_value cfn ce (BaseT BoolT) e)
                        (\op WK st. P ==> word_kind_operand WK op)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body cfn ce ann ty (BoolChain is_and n) args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  `compile_builtin_dispatch_body cfn ce ann ty (BoolChain is_and n) args =
    do result <- fresh_var;
       exit_lbl <- fresh_label "bool_exit";
       _ <- compile_bool_chain_ops cfn ce is_and result exit_lbl (bool_chain_operands is_and (n-1) (HD args));
       _ <- new_block exit_lbl;
       comp_return (StackValue ann (Var result))
    od` by
    (simp[FUN_EQ_THM, compile_builtin_dispatch_body_def, LET_THM, comp_bind_def, comp_return_def] >>
     gen_tac >> rpt (pairarg_tac >> gvs[])) >>
  pop_assum SUBST1_TAC >> irule word_kind_step_bind_fresh_tracked >> qexists_tac `P` >> gen_tac >> BETA_TAC >>
  irule word_kind_step_bind_plain >> conj_tac >>
  simp[combinTheory.K_DEF, word_kind_step_keep_tracked, word_kind_keep_fresh_label] >>
  gen_tac >> irule word_kind_step_bind_plain >> conj_tac >>
  simp[combinTheory.K_DEF, word_kind_step_chain] >>
  irule word_kind_step_bind_plain >> conj_tac >>
  simp[combinTheory.K_DEF, word_kind_step_keep_tracked, word_kind_keep_new_block] >>
  irule word_kind_step_return >> simp[vv_type_def] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_boolchain]:
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann (BoolChain b n) args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `word_kind_step Q (\WK st. T)
      (compile_builtin_dispatch_body (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv ann ty (BoolChain b n) args)
      (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_bool_dispatch >> conj_tac
     >~ [`P ==> is_word_type ann`] >- (fs[Abbr`P`] >> metis_tac[]) >>
     rpt strip_tac >> irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (simp[] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[Abbr`P`] >> strip_tac >>
     qexists_tac `env` >> simp[] >>
     fs[well_typed_expr_def, well_typed_builtin_app_def] >>
     Cases_on `args` >> gvs[] >> rename1 `head::rest` >> Cases_on `rest` >> gvs[well_typed_expr_def] >>
     mp_tac (Q.INST [`is_and` |-> `b`] word_kind_bool_chain_typed) >>
     disch_then (qspecl_then [`n-1`,`head`] mp_tac) >>
     simp[is_word_type_def, EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (BoolChain b n) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (fs[] >> first_assum ACCEPT_TAC) >> strip_tac >> qexists_tac `WK'` >> simp[] >> fs[Abbr`P`] >> metis_tac[]
QED

Theorem word_kind_step_emit_cond_word:
  opc <> ALLOCA /\ opc <> DALLOCA /\ opc <> PARAM /\
  (!WK st. A WK st /\ P /\ is_pointer_preserving_op opc ==>
    !u. MEM (Var u) ops ==> u IN WK) ==>
  word_kind_step Q A (emit_op opc ops)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `P` >> simp[]
  >- metis_tac[word_kind_step_emit_word] >>
  strip_tac >> irule word_kind_step_conseq >>
  qexistsl_tac [`\WK st. T`, `\v WK st. T`] >> simp[] >>
  irule word_kind_step_keep >> simp[SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_keep_emit_op]
QED

Theorem word_kind_step_bind_cond_word:
  word_kind_step Q A m (\v WK st. P ==> word_kind_operand WK v) /\
  (!v. word_kind_step Q (\WK st. P ==> word_kind_operand WK v) (f v) R) ==>
  word_kind_step Q A (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\v WK st. P ==> word_kind_operand WK v` >> simp[]
QED

Theorem word_kind_keep_clamp:
  word_kind_keep Q WK (K T) (compile_clamp v ty) (K (K T))
Proof
  Cases_on `type_bounds ty` >> Cases_on `is_signed_type ty` >>
  simp[compile_clamp_def, LET_THM] >> keep_sequence_tac
QED

Theorem word_kind_step_clamp_return:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
    (clamp_and_return v ty) (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[clamp_and_return_def, comp_ignore_bind_def] >>
  irule word_kind_step_bind_plain >> conj_tac >>
  simp[combinTheory.K_DEF, word_kind_step_keep_under, word_kind_keep_clamp] >>
  irule word_kind_step_return >> simp[]
QED

Theorem word_kind_step_wrap_truncate:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
    (wrap_truncate v ty) (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[wrap_truncate_def] >> IF_CASES_TAC >> simp[]
  >- (IF_CASES_TAC >> irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]) >>
  irule word_kind_step_return >> simp[]
QED

Theorem word_kind_keep_mul_check:
  word_kind_keep Q WK (K T) (compile_mul_overflow_check x y res sg bits) (K (K T))
Proof
  Cases_on `sg` >> Cases_on `bits = 256` >>
  simp[compile_mul_overflow_check_def, LET_THM] >> keep_sequence_tac
QED

val binop_keep_tac = ho_match_mp_tac word_kind_step_keep_under >>
  simp[word_kind_keep_emit_op, word_kind_keep_emit_void,
       word_kind_keep_return_plain, word_kind_keep_emit_inst_empty,
       word_kind_keep_clamp, word_kind_keep_mul_check] >> NO_TAC;

val binop_tail_tac = REPEAT (FIRST [
  IF_CASES_TAC >> simp[],
  (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def, word_kind_operand_def] >> NO_TAC),
  (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC),
  (irule word_kind_step_clamp_return >> NO_TAC),
  (irule word_kind_step_wrap_truncate >> NO_TAC),
  irule word_kind_step_bind_plain >> conj_tac,
  gen_tac >> simp[], binop_keep_tac]);

Theorem word_kind_step_safe_add:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y)
    (compile_safe_add x y ty) (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_add_def, LET_THM, comp_ignore_bind_def] >> irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac
  >- (gen_tac >> simp[] >> binop_tail_tac) >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def, word_kind_operand_def] >> metis_tac[]
QED

Theorem word_kind_step_safe_sub:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK y)
    (compile_safe_sub x y ty) (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_sub_def, LET_THM, comp_ignore_bind_def] >> irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac
  >- (gen_tac >> simp[] >> binop_tail_tac) >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def, word_kind_operand_def] >> metis_tac[]
QED

Theorem word_kind_step_safe_mul:
  word_kind_step Q (\WK st. T) (compile_safe_mul x y ty)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_mul_def, LET_THM, comp_ignore_bind_def] >>
  irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac
  >- (gen_tac >> simp[] >> irule word_kind_step_bind_plain >> conj_tac
      >- (gen_tac >> simp[] >> irule word_kind_step_bind_cond_word >> qexists_tac `P` >>
          conj_tac >- (gen_tac >> simp[] >> binop_tail_tac) >> binop_tail_tac) >>
      binop_tail_tac) >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_step_safe_div:
  word_kind_step Q (\WK st. T) (compile_safe_div x y ty)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_div_def, comp_ignore_bind_def] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[],
     (irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac >>
      FIRST [gen_tac >> simp[] >> binop_tail_tac,
             irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]] >> NO_TAC),
     (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC),
     irule word_kind_step_bind_plain >> conj_tac, gen_tac >> simp[], binop_keep_tac])
QED

Theorem word_kind_step_safe_decimal_div:
  word_kind_step Q (\WK st. T) (compile_safe_decimal_div x y d ty)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_decimal_div_def, comp_ignore_bind_def] >>
  REPEAT (FIRST [
     (irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac >>
      FIRST [gen_tac >> simp[] >> binop_tail_tac,
             irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]] >> NO_TAC),
     irule word_kind_step_bind_plain >> conj_tac, gen_tac >> simp[], binop_keep_tac])
QED

Theorem word_kind_step_safe_mod:
  word_kind_step Q (\WK st. T) (compile_safe_mod x y ty)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_safe_mod_def, comp_ignore_bind_def] >> binop_tail_tac
QED

Theorem word_kind_step_safe_pow:
  word_kind_step Q (\WK st. T) (compile_safe_pow x y ty b e)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `b` >> Cases_on `e` >> simp[compile_safe_pow_def, LET_THM, comp_ignore_bind_def] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[],
     (irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac >>
      FIRST [gen_tac >> simp[] >> binop_tail_tac,
             irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]] >> NO_TAC),
     (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC),
     irule word_kind_step_bind_plain >> conj_tac, gen_tac >> simp[], binop_keep_tac])
QED

Theorem word_kind_step_compare:
  word_kind_step Q (\WK st. T) (compile_compare op x y ty)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `op` >> simp[compile_compare_def, LET_THM, comp_ignore_bind_def] >> binop_tail_tac
QED

Theorem word_kind_step_binop:
  word_kind_step Q
    (\WK st. P /\ MEM op [Add;Sub;UnsafeAdd;UnsafeSub] ==>
          word_kind_operand WK x /\ word_kind_operand WK y)
    (compile_binop op x y ty b e) (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `op` >>
  simp[compile_binop_def, builtinSimpleTheory.compile_select_def, LET_THM, comp_ignore_bind_def,
       word_kind_step_safe_add, word_kind_step_safe_sub, word_kind_step_safe_mul,
       word_kind_step_safe_div, word_kind_step_safe_decimal_div, word_kind_step_safe_mod,
       word_kind_step_safe_pow, word_kind_step_compare] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[word_kind_step_safe_div, word_kind_step_safe_decimal_div],
     (irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac >>
      FIRST [gen_tac >> simp[] >> binop_tail_tac,
             irule word_kind_step_emit_cond_word >>
             simp[is_pointer_preserving_op_def, word_kind_operand_def] >> metis_tac[]] >> NO_TAC),
     (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC),
     (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC),
     irule word_kind_step_bind_plain >> conj_tac, gen_tac >> simp[], binop_keep_tac])
QED

Theorem word_kind_step_hash:
  word_kind_step Q (\WK st. T) (compile_bytestring_hash x)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[compile_bytestring_hash_def] >> binop_tail_tac
QED

Theorem word_kind_keep_membership_eqs:
  !es. word_kind_keep Q WK (K T) (emit_membership_eqs needle es) (K (K T))
Proof
  Induct >> simp[emit_membership_eqs_def] >> keep_sequence_tac >> first_assum ACCEPT_TAC
QED

Theorem word_kind_step_membership_eqs:
  word_kind_step Q (\WK st. T) (emit_membership_eqs needle es)
    (\rs WK st. !r rest. rs = r::rest ==> word_kind_operand WK r)
Proof
  Cases_on `es` >> simp[emit_membership_eqs_def] >- simp[word_kind_step_return] >>
  irule word_kind_step_bind_word >> conj_tac
  >- (gen_tac >> simp[] >> irule word_kind_step_bind_plain >> conj_tac
      >- (gen_tac >> simp[word_kind_step_return]) >>
      ho_match_mp_tac word_kind_step_keep_under >>
      simp[word_kind_keep_membership_eqs]) >>
  irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_step_fold_membership_or:
  !es acc. word_kind_step Q (\WK st. word_kind_operand WK acc)
    (fold_membership_or acc es) (\r WK st. word_kind_operand WK r)
Proof
  Induct >> simp[fold_membership_or_def, word_kind_step_return] >>
  rpt gen_tac >> irule word_kind_step_bind_word >> simp[] >>
  irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_step_fold_membership_and:
  !es acc. word_kind_step Q (\WK st. word_kind_operand WK acc)
    (fold_membership_and acc es) (\r WK st. word_kind_operand WK r)
Proof
  Induct >> simp[fold_membership_and_def, word_kind_step_return] >>
  rpt gen_tac >> irule word_kind_step_bind_plain >> conj_tac
  >- (gen_tac >> simp[] >> irule word_kind_step_bind_word >> simp[] >>
      irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def]) >>
  ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_emit_op]
QED

Theorem word_kind_step_list_membership:
  word_kind_step Q (\WK st. T) (compile_list_membership_in needle es)
    (\r WK st. word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_list_membership_notin needle es)
    (\r WK st. word_kind_operand WK r)
Proof
  simp[compile_list_membership_in_def, compile_list_membership_notin_def] >>
  conj_tac >> irule word_kind_step_bind >>
  qexists_tac `\rs WK st. !r rest. rs = r::rest ==> word_kind_operand WK r` >>
  simp[word_kind_step_membership_eqs] >> qx_gen_tac `rs` >>
  Cases_on `rs` >> simp[word_kind_step_fold_membership_or] >>
  FIRST [(irule word_kind_step_return >> simp[word_kind_operand_def]),
         (irule word_kind_step_bind_word >> simp[word_kind_step_fold_membership_and] >>
         irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def])]
QED

Theorem word_kind_keep_assign_lit_under:
  (!st. A st ==> not_fresh_at st x) /\
  (!a b. A a /\ a.cs_next_var <= b.cs_next_var ==> A b) ==>
  word_kind_keep Q WK A (emit_inst ASSIGN [Lit w] [x]) (K A)
Proof
  rw[word_kind_keep_def] >>
  `A cs'` by
    (qpat_x_assum `!a b. A a /\ _ ==> A b` irule >> qexists_tac `cs` >>
     fs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def] >> gvs[]) >>
  `not_fresh_at cs x` by metis_tac[] >>
  fs[emit_inst_def, comp_bind_def, fresh_id_def, emit_def] >>
  fs[word_kind_extension_def, word_kind_closed_def, state_insts_def, all_blocks_def,
     MAP_APPEND, FLAT_APPEND, mk_inst_def, is_pointer_preserving_op_def, not_fresh_at_def] >>
  rpt conj_tac >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem word_kind_step_keep_mono:
  (!WK. word_kind_keep Q WK (K T) m (K (K T))) /\
  (!WK a b. A WK a /\ a.cs_next_var <= b.cs_next_var ==> A WK b) ==>
  word_kind_step Q A m (K A)
Proof
  rw[word_kind_step_def] >> fs[word_kind_keep_def] >> qexists_tac `WK` >> metis_tac[]
QED

Theorem word_kind_step_assign_lit_mono:
  (!WK st. B WK st ==> not_fresh_at st x) /\
  (!WK a b. B WK a /\ a.cs_next_var <= b.cs_next_var ==> B WK b) ==>
  word_kind_step Q B (emit_inst ASSIGN [Lit w] [x]) (K B)
Proof
  strip_tac >> irule word_kind_step_keep >> gen_tac >>
  mp_tac (Q.INST [`A` |-> `B WK`] word_kind_keep_assign_lit_under) >>
  simp[combinTheory.K_DEF] >> metis_tac[]
QED

Theorem word_kind_step_emit_reserved_mono:
  (!WK st. B WK st ==> EVERY (\x. x NOTIN WK /\ not_fresh_at st x) outs) /\
  (!WK a b. B WK a /\ a.cs_next_var <= b.cs_next_var ==> B WK b) ==>
  word_kind_step Q B (emit_inst opc ops outs) (K B)
Proof
  strip_tac >> irule word_kind_step_keep >> gen_tac >>
  mp_tac (Q.INST [`A` |-> `B WK`] word_kind_keep_emit_inst_under) >>
  simp[combinTheory.K_DEF] >> metis_tac[]
QED

Theorem word_kind_step_array_membership_loop:
  (!addr WK. word_kind_keep Q WK (K T) (loader addr) (K (K T))) ==>
  word_kind_step Q (\WK st. T)
    (compile_array_membership_loop needle arr_op len_op es off loader bound is_in)
    (\r WK st. word_kind_operand WK r)
Proof
  strip_tac >> simp[compile_array_membership_loop_def, comp_ignore_bind_def] >>
  irule word_kind_step_bind_fresh_tracked >> qexists_tac `T` >> simp[] >>
  qx_gen_tac `result` >>
  NTAC 8 (irule word_kind_step_bind_plain >> conj_tac THENL [
    gen_tac >> BETA_TAC,
    irule word_kind_step_keep_mono >>
      simp[word_kind_keep_fresh_label, word_kind_keep_emit_inst_empty, word_kind_keep_new_block] >>
      metis_tac[not_fresh_at_mono]]) >>
  irule word_kind_step_bind >>
  qexists_tac `\idx WK st. (idx NOTIN WK /\ not_fresh_at st idx) /\
                           not_fresh_at st result /\ result IN WK` >> conj_tac
  >- (qx_gen_tac `idx` >> simp[] >>
      Cases_on `bound` >> simp[] >> Cases_on `off > 0` >> simp[] >>
      REPEAT (FIRST [
        (irule word_kind_step_bind_plain >> conj_tac),
        gen_tac >> BETA_TAC,
        (irule word_kind_step_assign_lit_mono >> simp[] >> metis_tac[not_fresh_at_mono] >> NO_TAC),
        (irule word_kind_step_emit_reserved_mono >> simp[] >> metis_tac[not_fresh_at_mono] >> NO_TAC),
        (irule word_kind_step_keep_mono >>
         simp[word_kind_keep_emit_op, word_kind_keep_emit_void, word_kind_keep_return_plain,
              word_kind_keep_emit_inst_empty, word_kind_keep_new_block] >>
         (first_assum ACCEPT_TAC ORELSE metis_tac[not_fresh_at_mono]) >> NO_TAC),
        IF_CASES_TAC >> simp[],
        (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC),
        (irule word_kind_step_emit_word >> simp[is_pointer_preserving_op_def] >> NO_TAC)])) >>
  irule word_kind_step_keep >> gen_tac >>
  mp_tac word_kind_keep_fresh_var >> simp[word_kind_keep_def] >>
  metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_step_var_membership:
  word_kind_step Q (\WK st. T) (compile_var_array_membership ce needle vv rhs is_in)
    (\r WK st. word_kind_operand WK r)
Proof
  Cases_on `vv_location vv` >> Cases_on `rhs` >>
  simp[compile_var_array_membership_def, LET_THM] >>
  TRY (rename1 `case bd of Fixed _ => _ | Dynamic _ => _` >> Cases_on `bd` >> simp[]) >>
  REPEAT (FIRST [irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,
    (irule word_kind_step_keep_mono >> simp[word_kind_keep_compile_ptr_load, word_kind_keep_return_plain] >> NO_TAC),
    (irule word_kind_step_array_membership_loop >> simp[word_kind_keep_compile_ptr_load] >> NO_TAC)])
QED

Theorem word_kind_extend_multi:
  (!e. MEM e es ==> word_kind_extend Q (cfn ce (expr_type e) e) (K T)) ==>
  word_kind_extend Q (compile_multi_exprs cfn ce es) (K T)
Proof
  Induct_on `es` >> simp[compile_multi_exprs_def, word_kind_extend_return] >>
  rpt strip_tac >> irule word_kind_extend_bind >> simp[word_kind_extend_lower_value] >>
  gen_tac >> irule word_kind_extend_bind >> simp[word_kind_extend_return] >> metis_tac[]
QED

Theorem word_kind_step_bind_preserve_operand:
  word_kind_step Q (\WK st. T) m (\v WK st. P ==> word_kind_operand WK v) /\
  (!v. word_kind_step Q (\WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK v) (f v) R) ==>
  word_kind_step Q (\WK st. P ==> word_kind_operand WK x) (comp_bind m f) R
Proof
  strip_tac >> irule word_kind_step_bind >>
  qexists_tac `\v WK st. P ==> word_kind_operand WK x /\ word_kind_operand WK v` >> simp[] >>
  fs[word_kind_step_def] >> rpt strip_tac >> qpat_x_assum `!cs v cs' WK. _ ==> _` (drule_all_then strip_assume_tac) >>
  rename1 `word_kind_extension Q st WK st' Wout` >> qexists_tac `Wout` >>
  fs[word_kind_extension_def] >> metis_tac[word_kind_operand_mono]
QED

Theorem word_kind_step_let_plain:
  word_kind_step Q A m (K A) /\ (!v. word_kind_step Q A (f v) R) ==>
  word_kind_step Q A (\st. let (v,st') = m st in f v st') R
Proof
  strip_tac >> `((\st. let (v,st') = m st in f v st') = comp_bind m f)` by
    simp[FUN_EQ_THM, comp_bind_def] >> simp[word_kind_step_bind_plain]
QED

Theorem word_kind_step_bop_membership:
  (!e ty. word_kind_extend Q (cfn ce ty e) (K T)) /\ (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T)
    (\st. let (needle,st1) = lower_value cfn ce (expr_type e1) e1 st in
        case e2 of
          Builtin _ (MakeArray _ _) elems =>
            (let (elem_ops,st2) = compile_multi_exprs cfn ce elems st1 in
             if is_in then as_stack_val ann (compile_list_membership_in needle elem_ops st2)
             else as_stack_val ann (compile_list_membership_notin needle elem_ops st2))
        | _ => let (vv,st2) = cfn ce (expr_type e2) e2 st1 in
               as_stack_val ann (compile_var_array_membership ce needle vv (expr_type e2) is_in st2))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >> ho_match_mp_tac word_kind_step_let_plain >> conj_tac
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_step_extend >> simp[word_kind_extend_lower_value]) >>
  qx_gen_tac `needle` >> BETA_TAC >> Cases_on `e2` >> simp[] >>
  TRY (rename1 `case bi of MakeArray _ _ => _ | _ => _` >> Cases_on `bi` >> simp[]) >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_plain) >> conj_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  FIRST [
    (irule word_kind_step_extend >> simp[] >> NO_TAC),
    (irule word_kind_step_extend >> simp[word_kind_extend_multi] >> NO_TAC),
    (qx_gen_tac `vv` >> BETA_TAC >> irule word_kind_step_stack_val >> simp[] >>
     irule word_kind_step_conseq >> qexistsl_tac [`\WK st. T`,`\r WK st. word_kind_operand WK r`] >>
     simp[word_kind_step_var_membership] >> NO_TAC),
    (qx_gen_tac `vs` >> BETA_TAC >> Cases_on `is_in` >> simp[] >>
     irule word_kind_step_stack_val >> simp[] >>
     irule word_kind_step_conseq >> qexistsl_tac [`\WK st. T`,`\r WK st. word_kind_operand WK r`] >>
     simp[word_kind_step_list_membership] >> NO_TAC)]
QED

Theorem word_kind_step_bop_hash_one:
  word_kind_extend Q (cfn ce ct e) (K T) ==>
  word_kind_step Q (\WK st. T)
    (\st. case bytestring_literal_hash e of SOME h => (Lit h,st)
         | NONE => let (m,st1) = lower_value cfn ce ct e st in
                   compile_bytestring_hash m st1) (K (\WK st. T))
Proof
  strip_tac >> Cases_on `bytestring_literal_hash e` >> simp[]
  >- (ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_plain) >>
      simp[] >> conj_tac
      >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_step_extend >> simp[word_kind_extend_lower_value]) >>
      gen_tac >> CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_step_keep_mono >> simp[word_kind_keep_hash]) >>
  simp[word_kind_step_def] >> metis_tac[]
QED

Theorem word_kind_step_bop_hash:
  (!e ty. word_kind_extend Q (cfn ce ty e) (K T)) /\ (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T)
    (\st. let (h1,st2) = (case bytestring_literal_hash e1 of SOME h => (Lit h,st)
                           | NONE => let (m1,st1) = lower_value cfn ce (expr_type e1) e1 st in
                                     compile_bytestring_hash m1 st1) in
          let (h2,st4) = (case bytestring_literal_hash e2 of SOME h => (Lit h,st2)
                           | NONE => let (m2,st3) = lower_value cfn ce (expr_type e1) e2 st2 in
                                     compile_bytestring_hash m2 st3) in
          if op = Eq then as_stack_val ann (emit_op EQ [h1;h2] st4)
          else let (r,st5) = emit_op EQ [h1;h2] st4 in
               as_stack_val ann (emit_op ISZERO [r] st5))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >> ho_match_mp_tac word_kind_step_let_plain >> conj_tac
  >- (irule word_kind_step_bop_hash_one >> simp[]) >>
  gen_tac >> BETA_TAC >> ho_match_mp_tac word_kind_step_let_plain >> conj_tac
  >- (irule word_kind_step_bop_hash_one >> simp[]) >>
  gen_tac >> BETA_TAC >> Cases_on `op = Eq` >> simp[]
  >- (irule word_kind_step_stack_val >> simp[] >> irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]) >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_plain) >> conj_tac
  >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_step_keep_mono >> simp[word_kind_keep_emit_op]) >>
  gen_tac >> BETA_TAC >> irule word_kind_step_stack_val >> simp[] >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_step_bop_scalar:
  (P ==> is_word_type ann) /\
  word_kind_step Q (\WK st. T) (lower_value cfn ce (expr_type e1) e1)
    (\v WK st. P /\ MEM op [Add;Sub;UnsafeAdd;UnsafeSub] ==> word_kind_operand WK v) /\
  word_kind_step Q (\WK st. T) (lower_value cfn ce (expr_type e1) e2)
    (\v WK st. P /\ MEM op [Add;Sub;UnsafeAdd;UnsafeSub] ==> word_kind_operand WK v) ==>
  word_kind_step Q (\WK st. T)
    (\st. let (v1,st1) = lower_value cfn ce (expr_type e1) e1 st in
          let (v2,st2) = lower_value cfn ce (expr_type e1) e2 st1 in
          as_stack_val ann (compile_binop op v1 v2 (expr_type e1)
               (if op = Exp then expr_int_literal e1 else NONE)
               (if op = Exp then expr_int_literal e2 else NONE) st2))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  `((\st. let (v1,st1) = lower_value cfn ce (expr_type e1) e1 st in
          let (v2,st2) = lower_value cfn ce (expr_type e1) e2 st1 in
          as_stack_val ann (compile_binop op v1 v2 (expr_type e1)
               (if op = Exp then expr_int_literal e1 else NONE)
               (if op = Exp then expr_int_literal e2 else NONE) st2)) =
     comp_bind (lower_value cfn ce (expr_type e1) e1)
       (\v1. comp_bind (lower_value cfn ce (expr_type e1) e2)
         (\v2 st. as_stack_val ann (compile_binop op v1 v2 (expr_type e1)
               (if op = Exp then expr_int_literal e1 else NONE)
               (if op = Exp then expr_int_literal e2 else NONE) st))))` by simp[comp_bind_def, FUN_EQ_THM] >>
  pop_assum SUBST1_TAC >> irule word_kind_step_bind_cond_word >>
  qexists_tac `P /\ MEM op [Add;Sub;UnsafeAdd;UnsafeSub]` >> simp[] >> gen_tac >>
  irule word_kind_step_bind_preserve_operand >> fs[] >> gen_tac >>
  irule word_kind_step_stack_val >> simp[SIMP_RULE (srw_ss()) [] word_kind_step_binop]
QED

Theorem word_kind_bop_arg_typed:
  well_typed_expr env (Builtin ann (Bop bop) args) /\ is_word_type ann /\
  MEM bop [Add;Sub;UnsafeAdd;UnsafeSub] /\ MEM e [HD args;HD (TL args)] ==>
  well_typed_expr env e /\ is_word_type (expr_type e)
Proof
  simp[well_typed_expr_def, well_typed_builtin_app_def] >> strip_tac >>
  gvs[LENGTH_EQ_NUM_compute,well_typed_expr_def,well_typed_binop_def]
QED

Resume compile_expr_word_kind_general[general_bop]:
  rename1 `compile_builtin_dispatch cenv ann ty (Bop bop) args cs = (vv,cs')` >>
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann (Bop bop) args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  qabbrev_tac `sz = list_size expr_size args + cenv_defaults_size cenv` >>
  `!e ty. word_kind_extend Q (expr_child_callback sz compile_expr cenv ty e) (K T)` by
    (qx_gen_tac `e` >> qx_gen_tac `ct` >>
     `word_kind_step Q (\WK st. T) (expr_child_callback sz compile_expr cenv ct e)
       (\vv WK st. F ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
       (irule word_kind_step_callback_word >> simp[Abbr`sz`] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[word_kind_extend_def, word_kind_step_def]) >>
  `!ct e. MEM e [HD args;HD (TL args)] ==>
    word_kind_step Q (\WK st. T) (lower_value (expr_child_callback sz compile_expr) cenv ct e)
      (\v WK st. P /\ MEM bop [Add;Sub;UnsafeAdd;UnsafeSub] ==> word_kind_operand WK v)` by
    (rpt strip_tac >> irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (simp[Abbr`sz`] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[Abbr`P`] >> strip_tac >> qexists_tac `env` >> simp[] >>
     mp_tac (Q.INST [`env` |-> `env`, `ann` |-> `ann`, `args` |-> `args`,
                    `bop` |-> `bop`, `e` |-> `e`] word_kind_bop_arg_typed) >>
     gvs[] >> metis_tac[]) >>
  `P ==> is_word_type ann` by (fs[Abbr`P`] >> metis_tac[]) >>
  qabbrev_tac `cfn = expr_child_callback sz compile_expr` >>
  `word_kind_step Q (\WK st. T)
       (compile_builtin_dispatch_body cfn cenv ann ty (Bop bop) args)
       (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >> simp[compile_builtin_dispatch_body_def, LET_THM] >>
     Cases_on `(bop = In \/ bop = NotIn) /\ is_ArrayT (expr_type (HD (TL args)))` >> simp[]
     >- (ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_bop_membership) >> fs[]) >>
     Cases_on `is_bytestring_type (expr_type (HD args)) /\ (bop = Eq \/ bop = NotEq)` >> simp[]
     >- (ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_bop_hash) >> fs[]) >>
     ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_bop_scalar) >> fs[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (Bop bop) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (fs[Abbr`sz`,Abbr`cfn`] >> first_assum ACCEPT_TAC) >> strip_tac >> qexists_tac `WK'` >> simp[] >> fs[Abbr`P`] >> metis_tac[]
QED

Theorem word_kind_step_unary_let:
  word_kind_step Q A m (\v WK st. P ==> word_kind_operand WK v) /\
  (!v. word_kind_step Q (\WK st. P ==> word_kind_operand WK v) (f v) R) ==>
  word_kind_step Q A (\st. let (v,st') = m st in f v st') R
Proof
  strip_tac >> `((\st. let (v,st') = m st in f v st') = comp_bind m f)` by
    simp[FUN_EQ_THM, comp_bind_def] >> pop_assum SUBST1_TAC >>
  irule word_kind_step_bind_cond_word >> qexists_tac `P` >> simp[]
QED

Theorem word_kind_step_neg:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
    (compile_neg v ty) (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `type_bounds ty` >> simp[compile_neg_def, LET_THM, comp_ignore_bind_def] >>
  binop_tail_tac
QED

Theorem word_kind_step_invert:
  word_kind_step Q (\WK st. A WK) (compile_invert v ty ce)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `ty` >> simp[compile_invert_def, LET_THM] >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_step_unary_body:
  MEM bi [Not;Neg;Abs;Ceil;Floor;BlockHash;BlobHash] /\
  (!ct. word_kind_step Q (\WK st. T) (lower_value cfn ce ct (HD args))
     (\v WK st. P ==> word_kind_operand WK v)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body cfn ce ann ty bi args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  simp[MEM] >> strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_unary_let) >>
  (conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >> gen_tac >> BETA_TAC) >>
  Cases_on `expr_type (HD args) = BaseT BoolT` >> simp[] >>
  irule word_kind_step_stack_val >> simp[word_kind_step_neg, word_kind_step_invert] >>
  simp[builtinSimpleTheory.compile_builtin_abs_def, builtinSimpleTheory.compile_select_def,
       compile_ceil_def, compile_floor_def, compile_blockhash_def, compile_blobhash_def,
       comp_ignore_bind_def] >> binop_tail_tac
QED

Theorem word_kind_unary_arg_typed:
  MEM bi [Not;Neg;Abs;Ceil;Floor;BlockHash;BlobHash] /\
  well_typed_expr env (Builtin ann bi args) /\ is_word_type ann ==>
  well_typed_expr env (HD args) /\ is_word_type (expr_type (HD args))
Proof
  simp[MEM] >> strip_tac >> gvs[] >>
  Cases_on `args` >> gvs[well_typed_expr_def, well_typed_builtin_app_def, LENGTH_EQ_NUM_compute, is_word_type_def] >> metis_tac[]
QED

Theorem word_kind_general_unary_case:
  (!e ce ct st. expr_size e + cenv_defaults_size ce < list_size expr_size args + cenv_defaults_size cenv ==>
    !vv st' Q WK. compile_expr ce ct e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
              well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
              ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  MEM bi [Not;Neg;Abs;Ceil;Floor;BlockHash;BlobHash] /\
  compile_builtin_dispatch cenv ann ty bi args cs = (vv,cs') /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
      (!env. well_typed_expr env (Builtin ann bi args) /\
       (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type ann ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK'))
Proof
  strip_tac >>
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann bi args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `!ct. word_kind_step Q (\WK st. T)
    (lower_value (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv ct (HD args))
    (\v WK st. P ==> word_kind_operand WK v)` by
    (gen_tac >> irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (simp[] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[Abbr`P`] >> strip_tac >> qexists_tac `env` >> simp[] >>
     metis_tac[SIMP_RULE (srw_ss()) [MEM] word_kind_unary_arg_typed]) >>
  `word_kind_step Q (\WK st. T)
     (compile_builtin_dispatch_body (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr) cenv ann ty bi args)
     (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_unary_body >> simp[] >> fs[Abbr`P`] >> metis_tac[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty bi args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >> strip_tac >> qexists_tac `WK'` >> simp[] >>
  fs[Abbr`P`] >> metis_tac[]
QED

val unary_case_tac = irule word_kind_general_unary_case >> simp[] >>
  ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, qexists_tac `ty` >> first_assum ACCEPT_TAC];

Resume compile_expr_word_kind_general[general_other_builtin]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ Not _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ Neg _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ Abs _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ Ceil _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ Floor _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ BlockHash _ _ = _`] >- unary_case_tac
  >~ [`compile_builtin_dispatch _ _ _ BlobHash _ _ = _`] >- unary_case_tac
  >> suspend "general_remaining_builtin"
QED

Theorem word_kind_keep_zero_words:
  !n. word_kind_keep Q WK (K T) (compile_zero_words base_op n) (K (K T))
Proof
  Induct >> simp[compile_zero_words_def, word_kind_keep_return_plain, comp_ignore_bind_def] >>
  irule word_kind_keep_bind_plain >> simp[] >>
  keep_plain_tac
QED

Theorem word_kind_keep_empty_complex:
  word_kind_keep Q WK (K T) (compile_builtin_empty_complex sz flag) (K (K T))
Proof
  simp[compile_builtin_empty_complex_def, comp_ignore_bind_def] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_alloc_buffer] >>
  gen_tac >> irule word_kind_keep_bind_plain >> simp[word_kind_keep_return_plain] >>
  gen_tac >> Cases_on `flag` >> simp[] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_zero_words, word_kind_keep_emit_void, word_kind_keep_return_plain]
QED

Resume compile_expr_word_kind_general[general_other_type_builtin]:
  markerLib.RESUME_TAC
  >~ [`compile_type_builtin_dispatch _ _ _ Empty _ _ _ = _`] >-
    (qpat_x_assum `compile_type_builtin_dispatch _ _ _ Empty _ _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
     Cases_on `is_word_type ret_ty` >> simp[] >> rpt strip_tac >> gvs[]
     >- (qexists_tac `WK` >> simp[vv_type_def] >> metis_tac[word_kind_extension_refl]) >>
     pairarg_tac >> gvs[] >> qexists_tac `WK` >> conj_tac
     >- (mp_tac (Q.INST [`sz` |-> `type_memory_bytes cenv ret_ty`,
           `flag` |-> `is_bytestring_type ret_ty \/ (case ret_ty of ArrayT _ (Dynamic _) => T | _ => F)`]
           word_kind_keep_empty_complex) >> simp[word_kind_keep_def] >>
         disch_then (qspecl_then [`cs`, `buf`, `cs'`] mp_tac) >> simp[] >>
         metis_tac[word_kind_extension_refl]) >>
     fs[well_typed_expr_def, type_builtin_result_ok_def, vv_type_def] >> metis_tac[])
  >~ [`compile_type_builtin_dispatch _ _ _ MaxValue _ _ _ = _`] >-
    (qpat_x_assum `compile_type_builtin_dispatch _ _ _ MaxValue _ _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, LET_THM] >> pairarg_tac >>
     strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >> metis_tac[word_kind_extension_refl])
  >~ [`compile_type_builtin_dispatch _ _ _ MinValue _ _ _ = _`] >-
    (qpat_x_assum `compile_type_builtin_dispatch _ _ _ MinValue _ _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, LET_THM] >> pairarg_tac >>
     strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >> metis_tac[word_kind_extension_refl])
  >~ [`compile_type_builtin_dispatch _ _ _ Epsilon _ _ _ = _`] >-
    (qpat_x_assum `compile_type_builtin_dispatch _ _ _ Epsilon _ _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >>
     simp[compile_type_builtin_dispatch_body_def, LET_THM] >>
     strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >> metis_tac[word_kind_extension_refl])
  >> suspend "general_complex_type_builtin"
QED

Resume compile_expr_word_kind_general[general_name]:
  rpt strip_tac >>
  qpat_x_assum `compile_expr _ _ (Name _ _) _ = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def,
       compile_name_vv_def, comp_return_def, comp_bind_def, comp_ignore_bind_def] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[comp_bind_def, comp_return_def] >> rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  mp_tac (Q.INST [`Q` |-> `Q`, `WK` |-> `WK`, `opc` |-> `INVALID`, `ops` |-> `[]`]
    word_kind_keep_emit_inst_empty) >> simp[word_kind_keep_def] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_flag]:
  rpt strip_tac >>
  qpat_x_assum `compile_expr _ _ (FlagMember _ _ _) _ = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def,
       LET_THM] >> strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >>
  metis_tac[word_kind_extension_refl]
QED

Resume compile_expr_word_kind_general[general_top_name]:
  rpt strip_tac >>
  qpat_x_assum `compile_expr _ _ (TopLevelName _ _) _ = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def] >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[comp_bind_def, comp_return_def] >> rpt (pairarg_tac >> gvs[]) >>
  strip_tac >> gvs[] >> qexists_tac `WK` >> simp[vv_type_def] >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  mp_tac (Q.INST [`Q` |-> `Q`, `WK` |-> `WK`, `opc` |-> `INVALID`, `ops` |-> `[]`]
    word_kind_keep_emit_inst_empty) >> simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_store_byte_chunks:
  !p bs off. word_kind_keep Q WK (K T) (compile_store_byte_chunks p bs off) (K (K T))
Proof
  recInduct compile_store_byte_chunks_ind >> rpt gen_tac >> strip_tac >>
  simp[Once compile_store_byte_chunks_def, LET_THM, comp_ignore_bind_def,
       word_kind_keep_return_plain] >> rpt strip_tac >>
  keep_plain_tac >> simp[]
QED

Theorem word_kind_keep_bytelike_literal:
  word_kind_keep Q WK (K T) (compile_bytelike_literal bs len) (K (K T))
Proof
  simp[compile_bytelike_literal_def, LET_THM, comp_ignore_bind_def] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_alloc_buffer] >>
  gen_tac >> irule word_kind_keep_bind_plain >> simp[word_kind_keep_store_byte_chunks] >>
  keep_plain_tac
QED

Theorem word_kind_keep_literal_vv:
  word_kind_keep Q WK (K T) (compile_literal_vv ty l)
    (\vv st. vv_type vv = ty /\ !t u. vv <> StackValue t (Var u))
Proof
  Cases_on `l` >> simp[compile_literal_vv_def]
  >~ [`compile_literal_vv _ (BoolL _)`] >-
    (Cases_on `b` >> simp[compile_literal_vv_def] >> irule word_kind_keep_return >> simp[vv_type_def]) >>
  rpt BasicProvers.TOP_CASE_TAC >> simp[] >>
  REPEAT (FIRST [irule word_kind_keep_return >> simp[vv_type_def],
    irule word_kind_keep_bind >> qexists_tac `K (K T)` >>
      simp[word_kind_keep_bytelike_literal] >> gen_tac >> BETA_TAC])
QED

Resume compile_expr_word_kind_general[general_literal]:
  rpt strip_tac >>
  qpat_x_assum `compile_expr _ _ (Literal _ _) _ = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def] >> strip_tac >>
  rename1 `compile_literal_vv ann lit cs = (vv,cs')` >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  mp_tac (Q.INST [`Q` |-> `Q`, `WK` |-> `WK`, `ty` |-> `ann`, `l` |-> `lit`]
    word_kind_keep_literal_vv) >> simp[word_kind_keep_def] >>
  disch_then (qspecl_then [`cs`,`vv`,`cs'`] mp_tac) >> simp[] >>
  strip_tac >> qexists_tac `WK` >> simp[] >> metis_tac[]
QED

Theorem word_kind_step_bind_track_assign:
  word_kind_step Q (\WK st. T) m (\op WK st. P ==> word_kind_operand WK op) /\
  word_kind_step Q (\WK st. not_fresh_at st x /\ (x IN WK <=> P)) k R ==>
  word_kind_step Q (\WK st. not_fresh_at st x /\ (x IN WK <=> P))
    (comp_bind m (\op. comp_bind (emit_inst ASSIGN [op] [x]) (\_. k))) R
Proof
  strip_tac >> irule word_kind_step_bind_tracked_word >> simp[] >> gen_tac >>
  irule word_kind_step_bind >>
  qexists_tac `\v WK st. not_fresh_at st x /\ (x IN WK <=> P)` >>
  simp[] >> mp_tac (Q.INST [`x` |-> `x`, `P` |-> `P`, `op` |-> `op`] word_kind_step_assign_tracked) >>
  simp[word_kind_step_def] >> metis_tac[]
QED

Theorem word_kind_step_word_ifexp:
  is_word_type ann /\
  word_kind_extend Q (cfn cenv (BaseT BoolT) cond_e) (K T) /\
  word_kind_step Q (\WK st. T) (lower_value cfn cenv ty then_e)
    (\op WK st. P ==> word_kind_operand WK op) /\
  word_kind_step Q (\WK st. T) (lower_value cfn cenv ty else_e)
    (\op WK st. P ==> word_kind_operand WK op) ==>
  word_kind_step Q (\WK st. T)
    (compile_expr_body cfn bfn tfn cenv ty (IfExp ann cond_e then_e else_e))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  `compile_expr_body cfn bfn tfn cenv ty (IfExp ann cond_e then_e else_e) =
    do cond <- lower_value cfn cenv (BaseT BoolT) cond_e;
       res <- fresh_var;
       tl <- fresh_label "then";
       el <- fresh_label "else";
       xl <- fresh_label "exit";
       _ <- emit_inst JNZ [cond; Label tl; Label el] [];
       _ <- new_block tl;
       then_op <- lower_value cfn cenv ty then_e;
       _ <- emit_inst ASSIGN [then_op] [res];
       _ <- emit_inst JMP [Label xl] [];
       _ <- new_block el;
       else_op <- lower_value cfn cenv ty else_e;
       _ <- emit_inst ASSIGN [else_op] [res];
       _ <- emit_inst JMP [Label xl] [];
       _ <- new_block xl;
       comp_return (StackValue ann (Var res))
    od` by
    (simp[FUN_EQ_THM, compile_expr_body_def, expr_type_def, compile_ifexp_arm_def,
      ifexp_arm_refs_def, pad_refs_def, merge_else_edge_def, lower_value_def,
      comp_bind_def, comp_return_def, LET_THM] >>
     gen_tac >> rpt (pairarg_tac >> gvs[comp_bind_def, comp_return_def])) >>
  pop_assum SUBST1_TAC >>
  irule word_kind_step_bind_plain >> conj_tac
  >- (gen_tac >> BETA_TAC >> irule word_kind_step_bind_fresh_tracked >> qexists_tac `P` >> gen_tac >> BETA_TAC >>
      REPEAT (FIRST [irule word_kind_step_bind_track_assign >> conj_tac,
                     irule word_kind_step_bind_plain >> conj_tac,
                     gen_tac >> BETA_TAC,
                     (simp[combinTheory.K_DEF] >> irule word_kind_step_keep_tracked >>
                      simp[word_kind_keep_emit_inst_empty, word_kind_keep_fresh_label,
                           word_kind_keep_new_block] >> NO_TAC),
                     first_assum ACCEPT_TAC,
                     (irule word_kind_step_return >> simp[vv_type_def] >> NO_TAC)])) >>
  simp[combinTheory.K_DEF] >>
  irule (SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_plain_extend) >>
  metis_tac[word_kind_extend_lower_value, combinTheory.K_DEF]
QED

Resume compile_expr_word_kind_general[general_ifexp_word]:
  qabbrev_tac `sz = expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv` >>
  qabbrev_tac `P = ?env. well_typed_expr env (IfExp ann cond_e then_e else_e) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `!ce ct child. expr_size child + cenv_defaults_size ce < sz ==>
    word_kind_extend Q (expr_child_callback sz compile_expr ce ct child) (K T)` by
    (rpt strip_tac >> irule word_kind_extend_callback >> simp[] >>
     qexists_tac `\e ce vv WK. !env. well_typed_expr env e /\
       (!id t. FLOOKUP env.var_types id = SOME t ==>
          well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK)` >>
     BETA_TAC >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  `!e. MEM e [cond_e;then_e;else_e] ==> expr_size e + cenv_defaults_size cenv < sz` by
    (rw[Abbr`sz`, expr_size_def] >> simp[]) >>
  `!e. MEM e [then_e;else_e] ==> word_kind_step Q (\WK st. T)
     (lower_value (expr_child_callback sz compile_expr) cenv ty e)
     (\op WK st. P ==> word_kind_operand WK op)` by
    (rpt strip_tac >> irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (qunabbrev_tac `sz` >> first_assum ACCEPT_TAC) >>
     fs[Abbr`P`, well_typed_expr_def] >> metis_tac[type_widens_to_word]) >>
  `!bfn tfn. word_kind_step Q (\WK st. T)
     (compile_expr_body (expr_child_callback sz compile_expr) bfn tfn cenv ty (IfExp ann cond_e then_e else_e))
     (\vv WK st. P ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (rpt gen_tac >> irule word_kind_step_word_ifexp >> simp[] >> rpt conj_tac >>
     first_x_assum irule >> simp[]) >>
  qpat_x_assum `compile_expr cenv ty (IfExp ann cond_e then_e else_e) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), Abbr`sz`] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!bfn tfn. word_kind_step Q _ _ _` mp_tac >>
  simp[word_kind_step_def] >>
  disch_then (qspecl_then
    [`builtin_child_callback (expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv) compile_builtin_dispatch`,
     `type_child_callback (expr_size (IfExp ann cond_e then_e else_e) + cenv_defaults_size cenv) compile_type_builtin_dispatch`,
     `cs`,`vv`,`cs'`,`WK`] mp_tac) >> simp[] >>
  qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >> simp[] >> strip_tac >>
  qexists_tac `WK'` >> simp[expr_type_def] >> fs[Abbr `P`] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_attribute]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (Attribute ann base_e fld) cs = (vv,cs')` >>
  `expr_size base_e + cenv_defaults_size cenv <
     expr_size (Attribute ann base_e fld) + cenv_defaults_size cenv` by simp[expr_size_def] >>
  qpat_x_assum `compile_expr cenv ty (Attribute ann base_e fld) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def] >>
  strip_tac >>
  `?WM. word_kind_extension Q cs WK cs' WM /\ (?p. vv = LocatedValue ann p)` by
    (irule compile_attribute_word_kind_frame >>
     qexistsl_tac [`base_e`,`cenv`,
       `expr_child_callback (expr_size (Attribute ann base_e fld) +
                             cenv_defaults_size cenv) compile_expr`, `fld`,`ty`] >>
     conj_tac >- (rpt gen_tac >> strip_tac >> gvs[expr_child_callback_def] >>
       rename1 `compile_expr cenv ty base_e cs = (base_vv,mid)` >>
       conj_tac >- metis_tac[compile_expr_grows] >>
       qpat_x_assum `!e ce ct st. _ ==> !vv cs' Q WK. compile_expr _ _ _ _ = _ /\ _ ==> _`
         (qspecl_then [`base_e`,`cenv`,`ty`,`cs`] mp_tac) >>
       simp[] >> disch_then (qspecl_then [`Q`,`WK`] mp_tac) >> simp[] >> metis_tac[]) >>
     qpat_x_assum `compile_attribute _ _ _ _ _ _ _ = _` mp_tac >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[expr_size_def]) >>
  qexists_tac `WM` >> gvs[vv_type_def, expr_type_def]
QED

Resume compile_expr_word_kind_general[general_expr_type_builtin]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (TypeBuiltin ann tb ret_ty args) cs = (vv,cs')` >>
  `compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (TypeBuiltin ann tb ret_ty args) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, expr_size_def,
          list_size_def, basicSizeTheory.option_size_def]) >>
  qpat_x_assum `!args ce a ct tb rt st. _ ==> !vv cs' Q WK. compile_type_builtin_dispatch _ _ _ _ _ _ _ = _ /\ _ ==> _`
    (qspecl_then [`args`,`cenv`,`ann`,`ty`,`tb`,`ret_ty`,`cs`] mp_tac) >>
  simp[expr_size_def, expr_type_def] >> metis_tac[]
QED

Theorem word_kind_compile_name_eq:
  compile_expr cenv ty (Name ann id) st = compile_name_vv cenv ann id st
Proof
  simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def]
QED

Theorem word_kind_expr_builtin_dispatch:
  compile_expr cenv ty (Builtin ann bi args) st =
  compile_builtin_dispatch cenv ann ty bi args st
Proof
  Cases_on `exprSimHypsDefs$names_builtin bi args`
  >- (qpat_x_assum `exprSimHypsDefs$names_builtin bi args` mp_tac >>
      map_every qid_spec_tac [`args`, `bi`] >>
      recInduct exprSimHypsDefsTheory.names_builtin_ind >>
      simp[exprSimHypsDefsTheory.names_builtin_def] >>
      ONCE_REWRITE_TAC [cj 1 compile_expr_raw_def] >>
      simp[compile_expr_body_def, expr_type_def] >>
      ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
      simp[compile_builtin_dispatch_body_def, compile_addmod_names_def,
           compile_mulmod_names_def, compile_powmod256_names_def,
           lower_value_def, comp_bind_def, LET_THM, list_size_def, expr_size_def] >>
      simp[word_kind_compile_name_eq] >> rpt strip_tac >> rpt (pairarg_tac >> gvs[])) >>
  simp[exprSimHypsDefsTheory.compile_expr_builtin_dispatch]
QED

Resume compile_expr_word_kind_general[general_expr_builtin]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (Builtin ann bi args) cs = (vv,cs')` >>
  fs[word_kind_expr_builtin_dispatch] >>
  qpat_x_assum `!args ce a ct bi st. _ ==> !vv cs' Q WK. compile_builtin_dispatch _ _ _ _ _ _ = _ /\ _ ==> _`
    (qspecl_then [`args`,`cenv`,`ann`,`ty`,`bi`,`cs`] mp_tac) >>
  simp[expr_size_def, expr_type_def] >> metis_tac[]
QED

Theorem word_kind_step_env_var:
  word_kind_step Q (\WK st. T) (compile_env_var item)
    (\op WK st. P ==> word_kind_operand WK op)
Proof
  Cases_on `item` >> simp[compile_env_var_def] >>
  binop_tail_tac
QED

Theorem word_kind_step_ptr_load:
  word_kind_step Q (\WK st. T) (compile_ptr_load is_ctor imm loc addr)
    (\op WK st. P ==> word_kind_operand WK op)
Proof
  Cases_on `loc` >> Cases_on `imm` >> simp[compile_ptr_load_def, compile_imm_load_word_def] >>
  binop_tail_tac
QED

Theorem word_kind_step_let_extend:
  word_kind_extend Q m (K T) /\
  (!v. word_kind_step Q (\WK st. T) (f v) R) ==>
  word_kind_step Q (\WK st. T) (\st. let (v,st') = m st in f v st') R
Proof
  strip_tac >>
  irule word_kind_step_let_plain >>
  simp[combinTheory.K_DEF, SIMP_RULE (srw_ss()) [combinTheory.K_DEF] word_kind_step_plain_extend] >>
  metis_tac[combinTheory.K_DEF, word_kind_step_plain_extend]
QED

Theorem word_kind_step_plain_builtin:
  MEM bi [CalldataLen;Len;AddMod;MulMod;PowMod256] /\
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body cfn ce ann ty bi args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  simp[MEM] >> strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  REPEAT (FIRST [ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >>
                   conj_tac,
                 irule word_kind_extend_lower_value >> simp[] >> NO_TAC,
                 first_assum ACCEPT_TAC,
                 gen_tac >> BETA_TAC,
                 irule word_kind_step_stack_val >> conj_tac]) >>
  simp[compile_builtin_calldatasize_def, compile_builtin_len_def,
       builtinMathTheory.compile_addmod_def, builtinMathTheory.compile_mulmod_def, builtinMathTheory.compile_pow_mod256_def,
       comp_ignore_bind_def, word_kind_step_ptr_load] >>
  binop_tail_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  metis_tac[word_kind_extend_lower_value]
QED

Theorem word_kind_general_plain_builtin:
  (!e ce ct st. expr_size e + cenv_defaults_size ce <
                   list_size expr_size args + cenv_defaults_size cenv ==>
    !vv st' Q WK. compile_expr ce ct e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
               well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
               ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  MEM bi [CalldataLen;Len;AddMod;MulMod;PowMod256] /\
  compile_builtin_dispatch cenv ann ty bi args cs = (vv,cs') /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env. well_typed_expr env (Builtin ann bi args) /\
       (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type ann ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK'))
Proof
  strip_tac >>
  `!e ct. word_kind_extend Q (expr_child_callback
        (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e) (K T)` by
    (qx_gen_tac `e` >> qx_gen_tac `ct` >>
     `word_kind_step Q (\WK st. T)
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e)
       (\vv WK st. F ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
       (irule word_kind_step_callback_word >> simp[] >>
        ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[word_kind_extend_def, word_kind_step_def]) >>
  `word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty bi args)
       (\vv WK st. is_word_type ann ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_plain_builtin >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty bi args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >> metis_tac[]
QED

val plain_builtin_tac =
  irule word_kind_general_plain_builtin >> simp[] >>
  ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, qexists_tac `ty` >> first_assum ACCEPT_TAC];

Resume compile_expr_word_kind_general[general_remaining_builtin]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ CalldataLen _ _ = _`] >- plain_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ Len _ _ = _`] >- plain_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ AddMod _ _ = _`] >- plain_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ MulMod _ _ = _`] >- plain_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ PowMod256 _ _ = _`] >- plain_builtin_tac
  >> suspend "general_remaining_builtin2"
QED

Resume compile_expr_word_kind_general[general_remaining_builtin2]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ (Env _) _ _ = _`] >-
    (qpat_x_assum `compile_builtin_dispatch _ _ _ (Env _) _ _ = _` mp_tac >>
     ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >>
     simp[compile_builtin_dispatch_body_def] >>
     Cases_on `compile_env_var e cs` >> rename1 `compile_env_var e cs = (op,mid)` >>
     simp[as_stack_val_def] >> strip_tac >> gvs[] >>
     `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
     mp_tac (Q.INST [`P` |-> `T`, `item` |-> `e`, `Q` |-> `Q`] word_kind_step_env_var) >>
     simp[word_kind_step_def] >>
     disch_then (qspecl_then [`cs`,`op`,`cs'`,`WK`] mp_tac) >>
     simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> simp[word_kind_operand_def, vv_type_def] >> metis_tac[word_kind_operand_def])
  >> suspend "general_remaining_builtin3"
QED

val word_alloc_tail_tac = REPEAT (FIRST [
  irule word_kind_step_bind_plain >> conj_tac,
  gen_tac >> BETA_TAC,
  (ho_match_mp_tac word_kind_step_keep_under >>
   simp[word_kind_keep_alloc_buffer, word_kind_keep_emit_void, word_kind_keep_emit_op,
        word_kind_keep_return_plain] >> NO_TAC),
  (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC)]);

Theorem word_kind_step_hash_builtins:
  word_kind_step Q (\WK st. T) (compile_keccak256_word op)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_keccak256_bytesm op m)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_keccak256_bytes op)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_sha256_word op)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_sha256_bytesm op m)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_sha256_bytes op)
    (\r WK st. P ==> word_kind_operand WK r) /\
  word_kind_step Q (\WK st. T) (compile_ecrecover a b c d)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[builtinHashingTheory.compile_keccak256_word_def,
       builtinHashingTheory.compile_keccak256_bytesm_def,
       builtinHashingTheory.compile_keccak256_bytes_def,
       builtinHashingTheory.compile_sha256_word_def,
       builtinHashingTheory.compile_sha256_bytesm_def,
       builtinHashingTheory.compile_sha256_bytes_def,
       compile_ecrecover_def, comp_ignore_bind_def] >>
  rpt conj_tac >> word_alloc_tail_tac >> simp[combinTheory.K_DEF] >>
  word_alloc_tail_tac
QED

Theorem word_kind_step_shift:
  word_kind_step Q (\WK st. T) (compile_shift v n sg signed_amt)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `signed_amt` >> Cases_on `sg` >>
  simp[builtinMathTheory.compile_shift_def, compile_select_def] >> binop_tail_tac
QED

Theorem word_kind_step_hash_shift_dispatch:
  MEM bi [Keccak256;Sha256;ECRecover;Shift] /\
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body cfn ce ann ty bi args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  simp[MEM] >> strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[],
                 ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >>
                   conj_tac,
                 (CONV_TAC (DEPTH_CONV ETA_CONV) >>
                  irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
                 first_assum ACCEPT_TAC,
                 gen_tac >> BETA_TAC,
                 irule word_kind_step_stack_val >> conj_tac]) >>
  simp[word_kind_step_hash_builtins, word_kind_step_shift] >>
  Cases_on `expr_type (HD args)` >> simp[is_bytestring_type_def] >>
  TRY (rename1 `expr_type (HD args) = BaseT bt` >> Cases_on `bt` >> simp[is_bytestring_type_def]) >>
  TRY (rename1 `BytesT bt` >> Cases_on `bt` >> simp[is_bytestring_type_def]) >>
  REPEAT (FIRST [ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >> conj_tac,
                 (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
                 first_assum ACCEPT_TAC, gen_tac >> BETA_TAC,
                 irule word_kind_step_stack_val >> conj_tac]) >>
  simp[word_kind_step_hash_builtins, word_kind_step_shift] >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac[word_kind_extend_lower_value]
QED

Theorem word_kind_general_hash_shift_builtin:
  (!e ce ct st. expr_size e + cenv_defaults_size ce <
                   list_size expr_size args + cenv_defaults_size cenv ==>
    !vv st' Q WK. compile_expr ce ct e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
               well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
               ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  MEM bi [Keccak256;Sha256;ECRecover;Shift] /\
  compile_builtin_dispatch cenv ann ty bi args cs = (vv,cs') /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env. well_typed_expr env (Builtin ann bi args) /\
       (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type ann ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK'))
Proof
  strip_tac >>
  `!e ct. word_kind_extend Q (expr_child_callback
        (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e) (K T)` by
    (qx_gen_tac `e` >> qx_gen_tac `ct` >>
     `word_kind_step Q (\WK st. T)
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e)
       (\vv WK st. F ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
       (irule word_kind_step_callback_word >> simp[] >>
        ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[word_kind_extend_def, word_kind_step_def]) >>
  `word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty bi args)
       (\vv WK st. is_word_type ann ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_hash_shift_dispatch >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty bi args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >> metis_tac[]
QED

val hash_shift_builtin_tac =
  irule word_kind_general_hash_shift_builtin >> simp[] >>
  ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, qexists_tac `ty` >> first_assum ACCEPT_TAC];

Resume compile_expr_word_kind_general[general_remaining_builtin3]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ Keccak256 _ _ = _`] >- hash_shift_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ Sha256 _ _ = _`] >- hash_shift_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ ECRecover _ _ = _`] >- hash_shift_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ Shift _ _ = _`] >- hash_shift_builtin_tac
  >> suspend "general_remaining_builtin4"
QED

Theorem word_kind_extend_let:
  word_kind_extend Q m (K T) /\ (!v. word_kind_extend Q (f v) R) ==>
  word_kind_extend Q (\st. let (v,st') = m st in f v st') R
Proof
  strip_tac >>
  `((\st. let (v,st') = m st in f v st') = comp_bind m f)` by
    simp[FUN_EQ_THM, comp_bind_def] >>
  pop_assum SUBST1_TAC >> simp[word_kind_extend_bind]
QED

Theorem word_kind_keep_ecpoints:
  word_kind_keep Q WK (K T) (compile_ecadd_points p1 p2) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_ecmul_point p s) (K (K T))
Proof
  simp[compile_ecadd_points_def, compile_ecmul_point_def, comp_ignore_bind_def] >>
  rpt conj_tac >> keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_extend_primitive_stack:
  word_kind_extend Q m (K T) ==>
  word_kind_extend Q (\st. as_stack_val ann (m st)) (K T)
Proof
  strip_tac >>
  `((\st. as_stack_val ann (m st)) =
      comp_bind m (\op. comp_return (StackValue ann op)))` by
     (simp[FUN_EQ_THM, comp_bind_def, comp_return_def, as_stack_val_def] >>
      gen_tac >> Cases_on `m st` >> simp[as_stack_val_def]) >>
  pop_assum SUBST1_TAC >> irule word_kind_extend_bind >>
  simp[word_kind_extend_return]
QED

Theorem word_kind_extend_ec_dispatch:
  MEM bi [ECAdd;ECMul] /\
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_builtin_dispatch_body cfn ce ann ty bi args) (K T)
Proof
  simp[MEM] >> strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def, LET_THM] >>
  REPEAT (FIRST [ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >> conj_tac,
                 gen_tac >> BETA_TAC,
                 (irule word_kind_extend_keep >> simp[word_kind_keep_unwrap, word_kind_keep_ecpoints] >> NO_TAC),
                 irule word_kind_extend_primitive_stack]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  metis_tac[word_kind_extend_lower_value, word_kind_extend_keep, word_kind_keep_unwrap,
            word_kind_keep_ecpoints]
QED

Theorem word_kind_general_ec_builtin:
  (!e ce ct st. expr_size e + cenv_defaults_size ce <
                   list_size expr_size args + cenv_defaults_size cenv ==>
    !vv st' Q WK. compile_expr ce ct e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
               well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
               ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  MEM bi [ECAdd;ECMul] /\
  compile_builtin_dispatch cenv ann ty bi args cs = (vv,cs') /\
  (!v. v IN WK ==> not_fresh_at cs v) /\
  (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
  word_kind_closed Q (state_insts cs) WK ==>
  ?WK'. word_kind_extension Q cs WK cs' WK' /\
        (!env. well_typed_expr env (Builtin ann bi args) /\
       (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
       (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
         cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
       is_word_type ann ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK'))
Proof
  strip_tac >>
  `!e ct. word_kind_extend Q (expr_child_callback
        (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e) (K T)` by
    (qx_gen_tac `e` >> qx_gen_tac `ct` >>
     `word_kind_step Q (\WK st. T)
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr cenv ct e)
       (\vv WK st. F ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
       (irule word_kind_step_callback_word >> simp[] >>
        ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[word_kind_extend_def, word_kind_step_def]) >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty bi args) (K T)` by
    (irule word_kind_extend_ec_dispatch >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty bi args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  fs[MEM] >> rpt strip_tac >> gvs[well_typed_expr_def,well_typed_builtin_app_def,is_word_type_def]
QED

val ec_builtin_tac =
  irule word_kind_general_ec_builtin >> simp[] >>
  ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, qexists_tac `ty` >> first_assum ACCEPT_TAC];

Resume compile_expr_word_kind_general[general_remaining_builtin4]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ ECAdd _ _ = _`] >- ec_builtin_tac
  >~ [`compile_builtin_dispatch _ _ _ ECMul _ _ = _`] >- ec_builtin_tac
  >> suspend "general_remaining_builtin5"
QED

Theorem word_kind_step_acc:
  word_kind_step Q (\WK st. T) (lower_value cfn ce (BaseT AddressT) e)
    (\r WK st. P ==> word_kind_operand WK r) ==>
  word_kind_step Q (\WK st. T) (compile_acc cfn ce e item)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  strip_tac >> Cases_on `item` >> Cases_on `is_self_addr e` >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_acc_def, LET_THM] >>
  REPEAT (FIRST [
    IF_CASES_TAC >> simp[],
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_unary_let) >>
      conj_tac,
    gen_tac >> BETA_TAC,
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> first_assum ACCEPT_TAC >> NO_TAC),
    (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC),
    (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC),
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_plain) >>
      conj_tac,
    (ho_match_mp_tac word_kind_step_keep_under >>
      simp[word_kind_keep_emit_op, word_kind_keep_emit_inst_empty] >> NO_TAC)]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[combinTheory.K_DEF] >>
  binop_tail_tac >>
  rw[word_kind_step_def, word_kind_operand_def] >> qexists_tac `WK` >> simp[] >>
  mp_tac (Q.INST [`opc` |-> `INVALID`,`ops` |-> `[]`] word_kind_keep_emit_inst_empty) >>
  simp[word_kind_keep_def] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_remaining_builtin5]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ (Acc _) _ _ = _`] >- suspend "general_acc"
  >> suspend "general_remaining_builtin6"
QED

Resume compile_expr_word_kind_general[general_acc]:
  rename1 `compile_builtin_dispatch cenv ann ty (Acc item) args cs = (vv,cs')` >>
  qabbrev_tac `P = ?env. well_typed_expr env (Builtin ann (Acc item) args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==> well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
      cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\ is_word_type ann` >>
  `word_kind_step Q (\WK st. T)
    (lower_value (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
      cenv (BaseT AddressT) (HD args))
    (\r WK st. P ==> word_kind_operand WK r)` by
    (irule word_kind_step_lower_value >> irule word_kind_step_callback_word >> conj_tac
     >- (simp[] >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
     fs[Abbr `P`] >> strip_tac >> qexists_tac `env` >> simp[] >>
     fs[well_typed_expr_def,well_typed_builtin_app_def,LENGTH_EQ_NUM_compute,is_word_type_def] >> gvs[well_typed_expr_def, is_word_type_def] >> first_assum ACCEPT_TAC) >>
  `word_kind_step Q (\WK st. T)
     (compile_builtin_dispatch_body (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (Acc item) args)
     (\vv WK st. P ==> is_word_type (vv_type vv) /\
       (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
     simp[compile_builtin_dispatch_body_def] >> irule word_kind_step_stack_val >>
     conj_tac >- (fs[Abbr `P`] >> metis_tac[]) >>
     irule word_kind_step_acc >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (Acc item) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> qexists_tac `WK'` >> simp[] >> fs[Abbr `P`] >> metis_tac[]
QED

Theorem word_kind_extend_make_tuple:
  !es tys off. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_make_tuple cfn ce es tys buf off) (K T)
Proof
  Induct >> simp[compile_make_tuple_def,word_kind_extend_return] >>
  rpt gen_tac >> strip_tac >> Cases_on `tys` >> simp[compile_make_tuple_def,LET_THM,comp_ignore_bind_def,word_kind_extend_return] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 first_assum irule >> simp[] >> NO_TAC,
                 (irule word_kind_extend_keep >>
                  simp[word_kind_keep_emit_op,word_kind_keep_unwrap,word_kind_keep_store_memory] >> NO_TAC)])
QED

Theorem word_kind_extend_make_array_elems:
  !es ix. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_make_array_elems cfn ce es ety esz flag buf ix) (K T)
Proof
  Induct >> simp[compile_make_array_elems_def,word_kind_extend_return] >>
  rpt gen_tac >> strip_tac >> simp[compile_make_array_elems_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 first_assum irule >> simp[] >> NO_TAC,
                 (irule word_kind_extend_keep >>
                  simp[word_kind_keep_emit_op,word_kind_keep_unwrap,word_kind_keep_store_memory] >> NO_TAC)])
QED

Theorem word_kind_extend_make_array:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_make_array cfn ce es ety esz flag buf) (K T)
Proof
  strip_tac >> Cases_on `flag` >> simp[compile_make_array_def,comp_ignore_bind_def] >>
  irule word_kind_extend_bind >>
  simp[word_kind_extend_make_array_elems,word_kind_extend_return,word_kind_extend_keep,
       word_kind_keep_emit_void]
QED

Theorem word_kind_extend_struct_lit:
  !fields off. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_struct_lit cfn ce ty fields buf off) (K T)
Proof
  Induct >> simp[compile_struct_lit_def,word_kind_extend_return] >>
  rpt gen_tac >> strip_tac >> Cases_on `h` >> simp[compile_struct_lit_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 first_assum irule >> simp[] >> NO_TAC,
                 (irule word_kind_extend_keep >>
                  simp[word_kind_keep_emit_op,word_kind_keep_unwrap,word_kind_keep_store_memory] >> NO_TAC)])
QED

Theorem word_kind_extend_as_ptr:
  word_kind_extend Q m (K T) ==>
  word_kind_extend Q (\st. as_ptr_val ann loc (m st)) (\vv. ?p. vv = LocatedValue ann p)
Proof
  rw[word_kind_extend_def] >>
  Cases_on `m st` >> gvs[as_ptr_val_def] >>
  first_x_assum (drule_all_then strip_assume_tac) >> metis_tac[]
QED

Theorem word_kind_extend_make_array_dispatch:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_builtin_dispatch_body cfn ce ann ty (MakeArray elt bnd) args)
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >> Cases_on `elt` >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def,LET_THM] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >>
  conj_tac >>
  FIRST [(CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >>
          simp[word_kind_keep_alloc_buffer] >> NO_TAC),
         (gen_tac >> BETA_TAC >> ho_match_mp_tac word_kind_extend_as_ptr >>
          CONV_TAC (DEPTH_CONV ETA_CONV) >>
          simp[word_kind_extend_make_tuple,word_kind_extend_make_array]) ]
QED

Theorem word_kind_extend_callback_total:
  (!e ce ct st. expr_size e + cenv_defaults_size ce <
                   sz ==>
    !vv st' Q WK. compile_expr ce ct e st = (vv,st') /\
    (!v. v IN WK ==> not_fresh_at st v) /\
    (!i x. MEM i (state_insts st) /\ MEM x i.inst_outputs ==> not_fresh_at st x) /\
    word_kind_closed Q (state_insts st) WK ==>
    ?WK'. word_kind_extension Q st WK st' WK' /\
          (!env. well_typed_expr env e /\
            (!id t. FLOOKUP env.var_types id = SOME t ==>
               well_formed_type env.type_defs t) /\
            (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
               ce.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
            is_word_type (expr_type e) ==> is_word_type (vv_type vv) /\
            (!t u. vv = StackValue t (Var u) ==> u IN WK'))) ==>
  word_kind_extend Q (expr_child_callback sz compile_expr cenv ty e) (K T)
Proof
  strip_tac >>
  `word_kind_step Q (\WK st. T)
    (expr_child_callback sz compile_expr cenv ty e)
    (\vv WK st. F ==> is_word_type (vv_type vv) /\ (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_callback_word >> simp[] >>
     ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  fs[word_kind_extend_def,word_kind_step_def]
QED

Resume compile_expr_word_kind_general[general_remaining_builtin6]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ (MakeArray _ _) _ _ = _`] >- suspend "general_make_array"
  >> suspend "general_remaining_builtin7"
QED

Resume compile_expr_word_kind_general[general_make_array]:
  rename1 `compile_builtin_dispatch cenv ann ty (MakeArray elt bnd) args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (MakeArray elt bnd) args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_make_array_dispatch >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (MakeArray elt bnd) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED

Theorem word_kind_extend_struct_body:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_expr_body cfn bfn tfn ce ty (StructLit ann name fields))
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_expr_body_def,expr_type_def,LET_THM] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >>
  conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >> simp[word_kind_keep_alloc_buffer]) >>
  gen_tac >> BETA_TAC >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >>
  conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[word_kind_extend_struct_lit]) >>
  gen_tac >> BETA_TAC >> rw[word_kind_extend_def] >>
  qexists_tac `WK` >> simp[]
QED

Resume compile_expr_word_kind_general[general_struct]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (StructLit ann name fields) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (StructLit ann name fields) + cenv_defaults_size cenv` >>
  `!bfn tfn. word_kind_extend Q (compile_expr_body
       (expr_child_callback sz compile_expr) bfn tfn cenv ty (StructLit ann name fields))
       (\vv. ?p. vv = LocatedValue ann p)` by
    (rpt gen_tac >> irule word_kind_extend_struct_body >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `compile_expr cenv ty (StructLit ann name fields) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def),Abbr`sz`] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!bfn tfn. word_kind_extend Q _ _` mp_tac >>
  simp[word_kind_extend_def] >>
  disch_then (qspecl_then
    [`builtin_child_callback (expr_size (StructLit ann name fields) + cenv_defaults_size cenv) compile_builtin_dispatch`,
     `type_child_callback (expr_size (StructLit ann name fields) + cenv_defaults_size cenv) compile_type_builtin_dispatch`,
     `cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >> simp[] >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Theorem word_kind_keep_slice_bounds:
  word_kind_keep Q WK (K T) (compile_assert_slice_bounds start len src_len) (K (K T))
Proof
  simp[builtinBytesTheory.compile_assert_slice_bounds_def,comp_ignore_bind_def] >>
  keep_sequence_tac
QED

Theorem word_kind_keep_slice_out:
  word_kind_keep Q WK (K T) (compile_slice_out_buf sz) (K (K T))
Proof
  simp[builtinBytesTheory.compile_slice_out_buf_def] >>
  keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_keep_slice:
  word_kind_keep Q WK (K T) (compile_bytestring_src src) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_slice_data src_len src start len sz) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_slice_calldata start len sz) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_slice_code start len sz) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_slice_extcode addr start len sz) (K (K T))
Proof
  simp[builtinBytesTheory.compile_bytestring_src_def,
       builtinBytesTheory.compile_slice_data_def,
       builtinBytesTheory.compile_slice_calldata_def,
       builtinBytesTheory.compile_slice_code_def,
       builtinBytesTheory.compile_slice_extcode_def,comp_ignore_bind_def] >>
  rpt conj_tac >> keep_sequence_tac >>
  simp[word_kind_keep_slice_bounds,word_kind_keep_slice_out,word_kind_keep_alloc_buffer] >>
  Cases_on `v` >> simp[] >> keep_sequence_tac
QED

Theorem word_kind_extend_concat:
  !es infos. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_concat cfn ce es data_ptr infos off) (K T)
Proof
  Induct >> simp[compile_concat_def,word_kind_extend_return] >>
  rpt gen_tac >> strip_tac >> namedCases_on `infos` ["","info rest"] >>
  simp[compile_concat_def,word_kind_extend_return] >>
  Cases_on `info` >> simp[] >> Cases_on `q` >>
  simp[compile_concat_def,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
                 gen_tac >> BETA_TAC,
                 (irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
                 first_assum irule >> simp[] >> NO_TAC,
                 (irule word_kind_extend_keep >>
                  simp[word_kind_keep_emit_op,word_kind_keep_emit_void] >> NO_TAC)])
QED

Theorem word_kind_keep_bind_fresh_under:
  (!a b. A a /\ a.cs_next_var <= b.cs_next_var ==> A b) /\
  (!v. word_kind_keep Q WK (\cs. A cs /\ v NOTIN WK /\ not_fresh_at cs v)
      (f v) (K (K T))) ==>
  word_kind_keep Q WK A (comp_bind fresh_var f) (K (K T))
Proof
  strip_tac >> irule word_kind_keep_bind >>
  qexists_tac `\v cs. A cs /\ v NOTIN WK /\ not_fresh_at cs v` >> simp[] >>
  rw[word_kind_keep_def] >>
  mp_tac (Q.INST [`WK` |-> `WK`,`Q` |-> `Q`] word_kind_keep_fresh_var) >>
  simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_keep_bind_under_final:
  word_kind_keep Q WK A m (K A) /\
  (!v. word_kind_keep Q WK A (f v) (K (K T))) ==>
  word_kind_keep Q WK A (comp_bind m f) (K (K T))
Proof
  strip_tac >> irule word_kind_keep_bind >> qexists_tac `K A` >> simp[]
QED

Theorem word_kind_keep_uint2str:
  word_kind_keep Q WK (K T) (compile_uint2str v n sz) (K (K T))
Proof
  simp[builtinStringsTheory.compile_uint2str_def,comp_ignore_bind_def] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_alloc_buffer] >> gen_tac >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_return_plain] >> gen_tac >>
  irule word_kind_keep_bind_fresh >> gen_tac >> BETA_TAC >>
  REPEAT (FIRST [irule word_kind_keep_bind_fresh_under >> conj_tac,
                 irule word_kind_keep_bind_under_final >> conj_tac,
                 gen_tac >> BETA_TAC,
                 (irule word_kind_keep_emit_inst_under >> simp[] >> metis_tac[not_fresh_at_mono] >> NO_TAC),
                 (irule word_kind_keep_plain_under >>
                  simp[word_kind_keep_emit_op,word_kind_keep_emit_void,word_kind_keep_emit_inst_empty,
                       word_kind_keep_fresh_label,word_kind_keep_new_block,word_kind_keep_return_plain] >>
                  metis_tac[not_fresh_at_mono] >> NO_TAC),
                 (irule word_kind_keep_return >> simp[] >> NO_TAC)]) >>
  metis_tac[not_fresh_at_mono]
QED

Theorem word_kind_extend_pair_let:
  word_kind_extend Q m (K T) /\
  (!x y. word_kind_extend Q (f x y) R) ==>
  word_kind_extend Q (\st. let ((x,y),st') = m st in f x y st') R
Proof
  strip_tac >>
  `((\st. let ((x,y),st') = m st in f x y st') =
       comp_bind m (\(x,y). f x y))` by
    (simp[FUN_EQ_THM,comp_bind_def] >> gen_tac >> pairarg_tac >> simp[] >>
     pairarg_tac >> simp[]) >>
  pop_assum SUBST1_TAC >> irule word_kind_extend_bind >> simp[] >>
  Cases >> simp[]
QED

Theorem word_kind_extend_bytes_dispatch:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  ((?n. bi = CalldataSlice n) \/ (?n. bi = Uint2Str n) \/
   (?n. bi = Slice n) \/ (?n. bi = Concat n)) ==>
  word_kind_extend Q (compile_builtin_dispatch_body cfn ce ann ty bi args)
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def,LET_THM] >>
  Cases_on `is_self_code (HD args)` >> Cases_on `is_extcode (HD args)` >>
  Cases_on `is_bytestring_type (expr_type (HD args))` >> simp[] >>
  REPEAT (FIRST [
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_pair_let) >> conj_tac,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >> conj_tac,
    gen_tac >> BETA_TAC,
    (ho_match_mp_tac word_kind_extend_as_ptr >> CONV_TAC (DEPTH_CONV ETA_CONV)),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_concat >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >>
     simp[word_kind_keep_alloc_buffer,word_kind_keep_emit_op,word_kind_keep_emit_void,
          word_kind_keep_slice,word_kind_keep_uint2str] >> NO_TAC),
    CHANGED_TAC (pairarg_tac >> gvs[])]) >>
  rw[word_kind_extend_def] >> qexists_tac `WK` >> simp[]
QED

Resume compile_expr_word_kind_general[general_remaining_builtin7]:
  markerLib.RESUME_TAC
  >~ [`compile_builtin_dispatch _ _ _ MethodId _ _ = _`] >- suspend "general_methodid"
  >~ [`compile_builtin_dispatch _ _ _ (CalldataSlice _) _ _ = _`] >- suspend "general_calldataslice"
  >~ [`compile_builtin_dispatch _ _ _ (Uint2Str _) _ _ = _`] >- suspend "general_uint2str"
  >~ [`compile_builtin_dispatch _ _ _ (Slice _) _ _ = _`] >- suspend "general_slice"
  >> suspend "general_concat"
QED

Resume compile_expr_word_kind_general[general_calldataslice]:
  rename1 `compile_builtin_dispatch cenv ann ty (CalldataSlice n) args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (CalldataSlice n) args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_bytes_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (CalldataSlice n) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED


Resume compile_expr_word_kind_general[general_uint2str]:
  rename1 `compile_builtin_dispatch cenv ann ty (Uint2Str n) args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (Uint2Str n) args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_bytes_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (Uint2Str n) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED


Resume compile_expr_word_kind_general[general_slice]:
  rename1 `compile_builtin_dispatch cenv ann ty (Slice n) args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (Slice n) args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_bytes_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (Slice n) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED


Resume compile_expr_word_kind_general[general_concat]:
  rename1 `compile_builtin_dispatch cenv ann ty (Concat n) args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (Concat n) args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_bytes_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> first_assum ACCEPT_TAC) >> simp[]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty (Concat n) args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED

Theorem word_kind_keep_method_id:
  word_kind_keep Q WK (K T) (compile_method_id_hash t v) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_method_id_runtime t v flag) (K (K T))
Proof
  `word_kind_keep Q WK (K T) (compile_method_id_hash t v) (K (K T))` by
    (Cases_on `t` >> simp[builtinHashingTheory.compile_method_id_hash_def] >>
     TRY (rename1 `compile_method_id_hash (BaseT bt) _` >> Cases_on `bt` >>
       simp[builtinHashingTheory.compile_method_id_hash_def]) >>
     TRY (rename1 `compile_method_id_hash (BaseT (BytesT bt)) _` >>
       Cases_on `bt` >> simp[builtinHashingTheory.compile_method_id_hash_def]) >>
     simp[builtinHashingTheory.compile_keccak256_bytes_def,
          builtinHashingTheory.compile_keccak256_bytesm_def,comp_ignore_bind_def] >>
     keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]) >>
  simp[builtinHashingTheory.compile_method_id_runtime_def,comp_ignore_bind_def] >>
  Cases_on `flag` >> simp[] >>
  keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_step_method_id_word:
  word_kind_step Q (\WK st. T) (compile_method_id_runtime t v T)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[builtinHashingTheory.compile_method_id_runtime_def] >>
  irule word_kind_step_bind_plain >> conj_tac
  >~ [`word_kind_step _ _ (compile_method_id_hash _ _) _`] >-
    (ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_method_id]) >>
  gen_tac >> BETA_TAC >> irule word_kind_step_bind_plain >> conj_tac
  >~ [`word_kind_step _ _ (emit_op SHR _) _`] >-
    (ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_emit_op]) >>
  gen_tac >> BETA_TAC >> irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac
  >~ [`word_kind_step _ _ (emit_op SHL _) _`] >-
    (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]) >>
  gen_tac >> BETA_TAC >> irule word_kind_step_return >> simp[]
QED

Theorem word_kind_step_method_id_dispatch:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body cfn ce ann ty MethodId args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_builtin_dispatch_body_def,LET_THM] >>
  Cases_on `method_id_literal (HD args)` >> simp[]
  >- (ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >>
      conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[]) >>
      gen_tac >> BETA_TAC >> Cases_on `ann = BaseT (BytesT (Fixed 4))` >> simp[]
      >- (irule word_kind_step_stack_val >> simp[word_kind_step_method_id_word,is_word_type_def]) >>
      `word_kind_extend Q
        (\st. as_ptr_val ann LocMemory
                  (compile_method_id_runtime (expr_type (HD args)) v F st))
        (\vv. ?p. vv = LocatedValue ann p)` by
        (irule word_kind_extend_as_ptr >> irule word_kind_extend_keep >> simp[word_kind_keep_method_id]) >>
      fs[word_kind_extend_def,word_kind_step_def] >> rpt strip_tac >>
      first_x_assum (drule_all_then strip_assume_tac) >> gvs[vv_type_def] >> metis_tac[]) >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >>
  irule word_kind_step_keep >> gen_tac >>
  irule word_kind_keep_conseq >>
  qexistsl_tac [`K T`,`\vv st. vv_type vv = ann /\ !t u. vv <> StackValue t (Var u)`] >>
  simp[word_kind_keep_literal_vv] >> metis_tac[]
QED

Resume compile_expr_word_kind_general[general_methodid]:
  rename1 `compile_builtin_dispatch cenv ann ty MethodId args cs = (vv,cs')` >>
  `word_kind_step Q (\WK st. T) (compile_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty MethodId args)
       (\vv WK st. is_word_type ann ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_method_id_dispatch >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `compile_builtin_dispatch cenv ann ty MethodId args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 2 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_builtin_dispatch_body _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> impl_tac >- (ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >> first_assum ACCEPT_TAC) >>
  metis_tac[]
QED

Theorem word_kind_step_extract32_load:
  word_kind_step Q (\WK st. T) (compile_extract32_load len src off)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  simp[builtinBytesTheory.compile_extract32_load_def,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,
    (ho_match_mp_tac word_kind_step_keep_under >>
       simp[word_kind_keep_slice_bounds,word_kind_keep_emit_op] >> NO_TAC),
    (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC)])
QED

Theorem word_kind_keep_clamp_basetype:
  word_kind_keep Q WK (K T) (compile_clamp_basetype op t) (\r st. r = op)
Proof
  Cases_on `t` >> simp[compile_clamp_basetype_def] >>
  TRY (rename1 `compile_clamp_basetype _ (BaseT bt)` >> Cases_on `bt` >> simp[compile_clamp_basetype_def]) >>
  TRY (rename1 `compile_clamp_basetype _ (BaseT (BytesT bt))` >>
       Cases_on `bt` >> simp[compile_clamp_basetype_def]) >>
  rpt (IF_CASES_TAC >> simp[]) >> simp[clamp_and_return_def,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_keep_bind >> qexists_tac `K (K T)` >> conj_tac,
    gen_tac >> BETA_TAC,
    (irule word_kind_keep_return >> simp[] >> NO_TAC),
    (simp[word_kind_keep_emit_op,word_kind_keep_emit_void,word_kind_keep_clamp] >> NO_TAC)])
QED

Theorem word_kind_step_clamp_basetype:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK op)
    (compile_clamp_basetype op t) (\r WK st. P ==> word_kind_operand WK r)
Proof
  irule word_kind_step_keep >> gen_tac >>
  mp_tac word_kind_keep_clamp_basetype >> simp[word_kind_keep_def] >> metis_tac[]
QED

Theorem word_kind_step_pair_let_extend:
  word_kind_extend Q m (K T) /\
  (!x y. word_kind_step Q (\WK st. T) (f x y) R) ==>
  word_kind_step Q (\WK st. T) (\st. let ((x,y),st') = m st in f x y st') R
Proof
  strip_tac >>
  `((\st. let ((x,y),st') = m st in f x y st') =
       (\st. let (p,st') = m st in (\(x,y). f x y st') p))` by
    (simp[FUN_EQ_THM] >> gen_tac >> pairarg_tac >> simp[] >> pairarg_tac >> simp[]) >>
  pop_assum SUBST1_TAC >> ho_match_mp_tac word_kind_step_let_extend >> simp[] >>
  Cases >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> metis_tac[]
QED

Theorem word_kind_step_extract32_tail:
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T)
    (\st. let (raw,st') = compile_extract32_load len src off st in
      as_stack_val ann (compile_clamp_basetype raw ret_ty st'))
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  `((\st. let (raw,st') = compile_extract32_load len src off st in
      as_stack_val ann (compile_clamp_basetype raw ret_ty st')) =
    comp_bind (compile_extract32_load len src off)
       (\raw st. as_stack_val ann (compile_clamp_basetype raw ret_ty st)))` by
    simp[FUN_EQ_THM,comp_bind_def] >>
  pop_assum SUBST1_TAC >>
  irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac
  >~ [`word_kind_step _ _ (compile_extract32_load _ _ _) _`] >-
    simp[word_kind_step_extract32_load] >>
  gen_tac >> BETA_TAC >> irule word_kind_step_stack_val >>
  simp[word_kind_step_clamp_basetype]
QED

Theorem word_kind_step_extract32_dispatch:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  (P ==> is_word_type ann) ==>
  word_kind_step Q (\WK st. T) (compile_type_builtin_dispatch_body cfn ce ann ty Extract32 ret_ty args)
    (\vv WK st. P ==> is_word_type (vv_type vv) /\
      (!t u. vv = StackValue t (Var u) ==> u IN WK))
Proof
  strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_type_builtin_dispatch_body_def,LET_THM] >>
  REPEAT (FIRST [
    (ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_extract32_tail) >> simp[] >> NO_TAC),
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_pair_let_extend) >> conj_tac,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >> conj_tac,
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >> simp[word_kind_keep_slice] >> NO_TAC),
    gen_tac >> BETA_TAC])
QED

Resume compile_expr_word_kind_general[general_complex_type_builtin]:
  markerLib.RESUME_TAC
  >~ [`compile_type_builtin_dispatch _ _ _ Extract32 _ _ _ = _`] >- suspend "general_extract32"
  >> suspend "general_abi_dispatch"
QED

Resume compile_expr_word_kind_general[general_extract32]:
  rename1 `compile_type_builtin_dispatch cenv ann ty Extract32 ret_ty args cs = (vv,cs')` >>
  `word_kind_step Q (\WK st. T) (compile_type_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty Extract32 ret_ty args)
       (\vv WK st. is_word_type ann ==> is_word_type (vv_type vv) /\
         (!t u. vv = StackValue t (Var u) ==> u IN WK))` by
    (irule word_kind_step_extract32_dispatch >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  qpat_x_assum `compile_type_builtin_dispatch cenv ann ty Extract32 ret_ty args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_type_builtin_dispatch_body _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> metis_tac[]
QED

Theorem word_kind_keep_abi_encode_static:
  word_kind_keep Q WK (K T) (compile_abi_encode_static dst src) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_abi_encode_static_info dst src info) (K (K T))
Proof
  Cases_on `info` >>
  simp[abiEncoderTheory.compile_abi_encode_static_def,
       abiEncoderTheory.compile_abi_encode_static_info_def,comp_ignore_bind_def] >>
  rpt conj_tac >> keep_sequence_tac
QED

Theorem word_kind_keep_abi_encode_dyn_static:
  word_kind_keep Q WK (K T) (compile_abi_encode_dyn_static_loop dst src info asz msz len) (K (K T))
Proof
  simp[abiEncoderTheory.compile_abi_encode_dyn_static_loop_def,comp_ignore_bind_def,LET_THM] >>
  keep_sequence_tac >>
  simp[word_kind_keep_alloc_buffer,word_kind_keep_abi_encode_static]
QED

Theorem word_kind_keep_abi_encode:
  (!dst cp ci dyn off dp.
    word_kind_keep Q WK (K T) (compile_abi_encode_child dst cp ci dyn off dp) (K (K T))) /\
  (!dst src info.
    word_kind_keep Q WK (K T) (compile_abi_encode_to_buf dst src info) (K (K T))) /\
  (!dst src elems so ho dp.
    word_kind_keep Q WK (K T) (compile_abi_encode_complex_elems dst src elems so ho dp) (K (K T))) /\
  (!dst src info asz msz len.
    word_kind_keep Q WK (K T) (compile_abi_encode_dyn_loop dst src info asz msz len) (K (K T)))
Proof
  ho_match_mp_tac abiEncoderTheory.compile_abi_encode_child_ind >> rpt conj_tac >>
  rpt strip_tac >> simp[Once abiEncoderTheory.compile_abi_encode_child_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [
    IF_CASES_TAC >> simp[],
    irule word_kind_keep_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,
    keep_atoms,
    (simp[word_kind_keep_alloc_buffer,word_kind_keep_abi_encode_static,
          word_kind_keep_abi_encode_dyn_static] >> NO_TAC),
    (first_x_assum irule >> simp[] >> NO_TAC)]) >>
  gvs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

Theorem word_kind_keep_abi_rows:
  !rows off. word_kind_keep Q WK (K T) (compile_abi_encode_value_rows ce dst cursor off rows) (K (K T))
Proof
  Induct >> simp[compile_abi_encode_value_rows_def,word_kind_keep_return_plain] >>
  Cases_on `h` >> simp[compile_abi_encode_value_rows_def,LET_THM,comp_ignore_bind_def] >>
  gen_tac >> REPEAT (FIRST [
    IF_CASES_TAC >> simp[],irule word_kind_keep_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,keep_atoms,
    (simp[word_kind_keep_unwrap,word_kind_keep_abi_encode,word_kind_keep_store_memory] >> NO_TAC)])
QED

Theorem word_kind_keep_abi_payload:
  word_kind_keep Q WK (K T) (compile_abi_encode_values_to_buf ce dst rows) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_abi_encode_payload ce single vals tys dst) (K (K T))
Proof
  `!v rs. word_kind_keep Q WK (K T) (compile_abi_encode_values_to_buf ce v rs) (K (K T))` by
    (simp[compile_abi_encode_values_to_buf_def,LET_THM,comp_ignore_bind_def] >>
     rpt gen_tac >> keep_sequence_tac >> simp[word_kind_keep_alloc_buffer,word_kind_keep_abi_rows]) >>
  simp[compile_abi_encode_payload_def] >> Cases_on `single` >> simp[] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_unwrap] >>
  gen_tac >> IF_CASES_TAC >> simp[word_kind_keep_abi_encode,comp_ignore_bind_def] >>
  keep_sequence_tac
QED

Theorem word_kind_keep_lower_abi_encode:
  (!dst. word_kind_keep Q WK (K T) (encode dst) (K (K T))) ==>
  word_kind_keep Q WK (K T) (lower_abi_encode mid maxlen encode) (K (K T))
Proof
  strip_tac >> Cases_on `mid` >>
  simp[builtinAbiTheory.lower_abi_encode_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[],irule word_kind_keep_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,keep_atoms,
                 (simp[word_kind_keep_alloc_buffer] >> NO_TAC)])
QED

Theorem word_kind_keep_abi_decode_clamp:
  word_kind_keep Q WK (K T) (compile_abi_clamp_basetype v ci) (K (K T))
Proof
  Cases_on `ci` >> simp[abiEncoderTheory.compile_abi_clamp_basetype_def,
    abiEncoderTheory.compile_abi_int_clamp_def,abiEncoderTheory.compile_abi_bytes_clamp_def,LET_THM] >>
  REPEAT (FIRST [IF_CASES_TAC >> simp[],keep_sequence_tac >> NO_TAC])
QED

Theorem word_kind_keep_abi_decode_basic:
  word_kind_keep Q WK (K T) (compile_abi_dec_addr bop pos) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_abi_decode_range_check lo hi bound) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_abi_decode_end_check hi bound) (K (K T)) /\
  word_kind_keep Q WK (K T) (compile_abi_decode_ptr_bound p par hi) (K (K T)) /\
  word_kind_keep Q WK (K T)
    (compile_abi_decode_static src dst opc (\v. compile_abi_clamp_basetype v ci)) (K (K T))
Proof
  simp[abiEncoderTheory.compile_abi_decode_range_check_def,
       abiEncoderTheory.compile_abi_decode_end_check_def,
       abiEncoderTheory.compile_abi_decode_ptr_bound_def,
       abiEncoderTheory.compile_abi_dec_addr_def,
       abiEncoderTheory.compile_abi_decode_static_def,comp_ignore_bind_def] >>
  Cases_on `bop = Lit 0w` >> simp[] >> rpt conj_tac >>
  keep_sequence_tac >> simp[word_kind_keep_abi_decode_clamp]
QED

Theorem word_kind_keep_abi_elem_ptr:
  word_kind_keep Q WK (K T)
    (compile_getelemptr_abi src dyn off opc bop hi) (K (K T)) /\
  word_kind_keep Q WK (K T)
    (compile_abi_decode_dyn_elem_ptr opc bop elem src hi sz) (K (K T))
Proof
  simp[abiEncoderTheory.compile_getelemptr_abi_def,
       abiEncoderTheory.compile_abi_decode_dyn_elem_ptr_def,comp_ignore_bind_def] >>
  Cases_on `dyn` >> Cases_on `hi = Lit 0w` >> Cases_on `opc = MLOAD` >>
  simp[] >> conj_tac >> keep_sequence_tac >> simp[word_kind_keep_abi_decode_basic]
QED

Theorem word_kind_keep_abi_decode_copy_case:
  word_kind_keep Q WK (K T) (emit_void CALLDATACOPY a) (K (K T)) /\
  word_kind_keep Q WK (K T) (emit_void DLOADBYTES b) (K (K T)) /\
  word_kind_keep Q WK (K T) (emit_void MCOPY c) (K (K T)) ==>
  word_kind_keep Q WK (K T)
    (case opc of CALLDATALOAD => emit_void CALLDATACOPY a
               | DLOAD => emit_void DLOADBYTES b
               | _ => emit_void MCOPY c) (K (K T))
Proof
  Cases_on `opc` >> simp[]
QED

Theorem word_kind_keep_abi_decode:
  (!dst src opc bop hi info.
    word_kind_keep Q WK (K T) (compile_abi_decode_to_buf dst src opc bop hi info) (K (K T))) /\
  (!dst src opc bop hi elems aoff voff.
    word_kind_keep Q WK (K T) (compile_abi_decode_complex_elems dst src opc bop hi elems aoff voff) (K (K T))) /\
  (!dst src opc bop hi info asz msz ip cnt.
    word_kind_keep Q WK (K T) (compile_abi_decode_dyn_loop dst src opc bop hi info asz msz ip cnt) (K (K T)))
Proof
  ho_match_mp_tac abiEncoderTheory.compile_abi_decode_to_buf_ind >> rpt conj_tac >>
  rpt strip_tac >> simp[Once abiEncoderTheory.compile_abi_decode_to_buf_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [
    IF_CASES_TAC >> simp[],
    irule word_kind_keep_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,keep_atoms,
    (simp[word_kind_keep_alloc_buffer,word_kind_keep_abi_decode_basic,
          word_kind_keep_abi_elem_ptr] >> NO_TAC),
    (irule word_kind_keep_abi_decode_copy_case >> simp[word_kind_keep_emit_void] >> NO_TAC),
    (first_x_assum irule >> simp[] >> NO_TAC)]) >>
  gvs[arithmeticTheory.ADD_COMM] >> metis_tac[]
QED

Theorem word_kind_keep_lower_abi_decode:
  word_kind_keep Q WK (K T) (lower_abi_decode data info amin amax sz) (K (K T))
Proof
  simp[builtinAbiTheory.lower_abi_decode_def,comp_ignore_bind_def] >>
  Cases_on `amin = amax` >> simp[] >> keep_sequence_tac >>
  simp[word_kind_keep_alloc_buffer,word_kind_keep_abi_decode]
QED

Theorem word_kind_extend_ext_call_args:
  !es tys. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_ext_call_args cfn ce kws tys es) (K T)
Proof
  Induct >> Cases_on `tys` >> simp[compile_ext_call_args_def,word_kind_extend_return] >>
  rpt strip_tac >>
  REPEAT (FIRST [
    irule word_kind_extend_bind >> conj_tac,
    gen_tac >> BETA_TAC,
    (simp[word_kind_extend_return] >> NO_TAC),
    (irule word_kind_extend_keep >> simp[word_kind_keep_snapshot] >> NO_TAC),
    (first_x_assum irule >> simp[] >> NO_TAC),
    (first_assum (irule o GEN_ALL) >> simp[] >> NO_TAC)])
QED

Theorem word_kind_extend_abi_dispatch:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  ((?flag mid. tb = AbiEncode flag mid) \/ (?flag. tb = AbiDecode flag)) ==>
  word_kind_extend Q (compile_type_builtin_dispatch_body cfn ce ann ty tb ret_ty args)
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_type_builtin_dispatch_body_def,LET_THM] >>
  REPEAT (FIRST [
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >> conj_tac,
    gen_tac >> BETA_TAC,
    (ho_match_mp_tac word_kind_extend_as_ptr >> CONV_TAC (DEPTH_CONV ETA_CONV)),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[compile_abi_encode_args_def,word_kind_extend_ext_call_args] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >>
      simp[word_kind_keep_unwrap,word_kind_keep_lower_abi_encode,word_kind_keep_abi_payload,
           word_kind_keep_lower_abi_decode] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> first_x_assum irule >> simp[] >> NO_TAC)])
QED

Resume compile_expr_word_kind_general[general_abi_dispatch]:
  markerLib.RESUME_TAC
  >~ [`compile_type_builtin_dispatch _ _ _ (AbiEncode _ _) _ _ _ = _`] >- suspend "general_abiencode"
  >> suspend "general_abidecode"
QED

Resume compile_expr_word_kind_general[general_abiencode]:
  rename1 `compile_type_builtin_dispatch cenv ann ty (AbiEncode flag mid) ret_ty args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_type_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (AbiEncode flag mid) ret_ty args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_abi_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >> simp[]) >>
  qpat_x_assum `compile_type_builtin_dispatch cenv ann ty (AbiEncode flag mid) ret_ty args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_type_builtin_dispatch_body _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED

Resume compile_expr_word_kind_general[general_abidecode]:
  rename1 `compile_type_builtin_dispatch cenv ann ty (AbiDecode flag) ret_ty args cs = (vv,cs')` >>
  `word_kind_extend Q (compile_type_builtin_dispatch_body
       (expr_child_callback (list_size expr_size args + cenv_defaults_size cenv) compile_expr)
       cenv ann ty (AbiDecode flag) ret_ty args) (\vv. ?p. vv = LocatedValue ann p)` by
    (irule word_kind_extend_abi_dispatch >> conj_tac >-
       (rpt gen_tac >> irule word_kind_extend_callback_total >> qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >> simp[]) >>
  qpat_x_assum `compile_type_builtin_dispatch cenv ann ty (AbiDecode flag) ret_ty args cs = _` mp_tac >>
  ONCE_REWRITE_TAC [cj 3 compile_expr_raw_def] >> CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_type_builtin_dispatch_body _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >> gvs[vv_type_def]
QED

Triviality wk_base_assignment_target_induct:
  !P. (!id. P (NameTarget id)) /\ (!nsid. P (TopLevelNameTarget nsid)) /\
      (!bt e. P bt ==> P (SubscriptTarget bt e)) /\
      (!bt s. P bt ==> P (AttributeTarget bt s)) ==> !bt. P bt
Proof
  rpt strip_tac >>
  `(∀e:expr. T) ∧ ∀bt. P bt` suffices_by simp[] >>
  ho_match_mp_tac (TypeBase.induction_of ``:base_assignment_target``) >> simp[]
QED

Theorem word_kind_extend_target_reference:
  !bt. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_target_reference cfn ce bt) (K T)
Proof
  recInduct wk_base_assignment_target_induct >> rpt conj_tac >> BETA_TAC >>
  rpt gen_tac >> TRY (DISCH_THEN ASSUME_TAC) >>
  simp[Once compile_target_reference_def,LET_THM] >> rpt strip_tac >>
  REPEAT (FIRST [
    irule word_kind_extend_bind >> conj_tac,
    gen_tac >> BETA_TAC,
    (irule word_kind_extend_return >> simp[] >> NO_TAC),
    (irule word_kind_extend_mapping_key >> simp[] >> NO_TAC),
    (irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (irule word_kind_extend_keep >>
      simp[word_kind_keep_mapping,word_kind_keep_tuple,word_kind_keep_array,
           word_kind_keep_compile_ptr_load,word_kind_keep_emit_op] >> NO_TAC),
    (first_x_assum irule >> simp[] >> NO_TAC),
    CHANGED_TAC (pairarg_tac >> gvs[]),
    BasicProvers.TOP_CASE_TAC >> simp[]])
QED

Theorem word_kind_extend_get_target:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_get_target_ptr cfn ce bt) (K T)
Proof
  strip_tac >> simp[compile_get_target_ptr_def] >>
  irule word_kind_extend_bind >> simp[word_kind_extend_target_reference,word_kind_extend_return]
QED

Theorem word_kind_keep_pop:
  word_kind_keep Q WK (K T)
    (compile_dynarray_pop base_op ws es ctor imm loc) (K (K T))
Proof
  simp[compile_dynarray_pop_def,LET_THM,comp_ignore_bind_def] >>
  keep_sequence_tac >> simp[]
QED

Theorem word_kind_extend_triple_let:
  word_kind_extend Q m (K T) /\
  (!x y z. word_kind_extend Q (f x y z) R) ==>
  word_kind_extend Q (\st. let ((x,y,z),st') = m st in f x y z st') R
Proof
  strip_tac >>
  `((\st. let ((x,y,z),st') = m st in f x y z st') =
       comp_bind m (\(x,y,z). f x y z))` by
    (simp[FUN_EQ_THM,comp_bind_def] >> gen_tac >> pairarg_tac >> simp[] >>
     rpt (CHANGED_TAC (pairarg_tac >> simp[]))) >>
  pop_assum SUBST1_TAC >> irule word_kind_extend_bind >> simp[] >>
  Cases >> Cases_on `r` >> simp[]
QED

Theorem word_kind_extend_pop_body:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_expr_body cfn bfn tfn ce ty (Pop ann bt))
    (\vv. ?p. vv = LocatedValue ann p)
Proof
  strip_tac >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_expr_body_def,expr_type_def,LET_THM] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_triple_let) >>
  conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_get_target >> simp[]) >>
  rpt gen_tac >> BETA_TAC >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >>
  conj_tac >- (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >> simp[word_kind_keep_pop]) >>
  gen_tac >> BETA_TAC >> rw[word_kind_extend_def] >> qexists_tac `WK` >> simp[]
QED

Resume compile_expr_word_kind_general[general_pop]:
  rpt strip_tac >>
  rename1 `compile_expr cenv ty (Pop ann bt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Pop ann bt) + cenv_defaults_size cenv` >>
  `!bfn tfn. word_kind_extend Q (compile_expr_body
       (expr_child_callback sz compile_expr) bfn tfn cenv ty (Pop ann bt))
       (\vv. ?p. vv = LocatedValue ann p)` by
    (rpt gen_tac >> irule word_kind_extend_pop_body >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `compile_expr cenv ty (Pop ann bt) cs = _` mp_tac >>
  simp[Once (cj 1 compile_expr_raw_def),Abbr`sz`] >> strip_tac >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `!bfn tfn. word_kind_extend Q _ _` mp_tac >>
  simp[word_kind_extend_def] >>
  disch_then (qspecl_then
    [`builtin_child_callback (expr_size (Pop ann bt) + cenv_defaults_size cenv) compile_builtin_dispatch`,
     `type_child_callback (expr_size (Pop ann bt) + cenv_defaults_size cenv) compile_type_builtin_dispatch`,
     `cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> qpat_x_assum `compile_expr_body _ _ _ _ _ _ _ = _` mp_tac >>
  CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[] >> strip_tac >> simp[] >>
  strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Theorem word_kind_keep_send:
  word_kind_keep Q WK (K T) (compile_send addr value gas) (K (K T))
Proof
  simp[builtinSystemTheory.compile_send_def,comp_ignore_bind_def] >> keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_keep_raw_revert:
  word_kind_keep Q WK (K T) (compile_raw_revert data) (K (K T))
Proof
  simp[builtinSystemTheory.compile_raw_revert_def,comp_ignore_bind_def] >> keep_sequence_tac
QED

Theorem word_kind_extend_gas_arg:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (\st. case es of [e] => lower_value cfn ce (BaseT (UintT 256)) e st
                                     | _ => (Lit 0w,st)) (K T)
Proof
  strip_tac >> Cases_on `es` >> simp[] >> TRY (Cases_on `t` >> simp[]) >>
  FIRST [CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[],
    rw[word_kind_extend_def] >> qexists_tac `WK` >> simp[]]
QED

Theorem word_kind_extend_void_call:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  ((?g. target = Send g) \/ target = RawLog \/ target = RawRevert \/ target = SelfDestructTarget) ==>
  word_kind_extend Q (compile_call cfn ce ann ty target args dflt) (\vv. vv = StackValue ann (Lit 0w))
Proof
  strip_tac >> gvs[] >>
  CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_call_def,LET_THM] >> Cases_on `args` >> simp[] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `t'` >> simp[]) >>
  REPEAT (FIRST [
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >> conj_tac,
    gen_tac >> BETA_TAC,
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_multi >> simp[] >> NO_TAC),
    (irule word_kind_extend_gas_arg >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >>
      simp[word_kind_keep_emit_op,word_kind_keep_emit_void,word_kind_keep_emit_inst_empty,
           word_kind_keep_alloc_buffer,word_kind_keep_send,word_kind_keep_raw_revert,
           builtinSystemTheory.compile_selfdestruct_def] >> NO_TAC),
    (rw[word_kind_extend_def] >> qexists_tac `WK` >> simp[] >> NO_TAC),
    BasicProvers.TOP_CASE_TAC >> simp[],
    IF_CASES_TAC >> simp[]])
QED

Resume compile_expr_word_kind_general[general_selfdestruct]:
  markerLib.RESUME_TAC
  >~ [`compile_expr _ _ (Call _ SelfDestructTarget _ _) _`] >- suspend "general_selfdestruct_only"
  >> suspend "general_create"
QED

Resume compile_expr_word_kind_general[general_send]:
  rename1 `compile_expr cenv ty (Call ann (Send gas) args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann (Send gas) args dflt) + cenv_defaults_size cenv` >>
  `word_kind_extend Q (compile_call (expr_child_callback sz compile_expr) cenv ann ty (Send gas) args dflt)
    (\vv. vv = StackValue ann (Lit 0w))` by
    (irule word_kind_extend_void_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (Send gas) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (Send gas) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Resume compile_expr_word_kind_general[general_rawlog]:
  rename1 `compile_expr cenv ty (Call ann RawLog args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann RawLog args dflt) + cenv_defaults_size cenv` >>
  `word_kind_extend Q (compile_call (expr_child_callback sz compile_expr) cenv ann ty RawLog args dflt)
    (\vv. vv = StackValue ann (Lit 0w))` by
    (irule word_kind_extend_void_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty RawLog args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann RawLog args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Resume compile_expr_word_kind_general[general_rawrevert]:
  rename1 `compile_expr cenv ty (Call ann RawRevert args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann RawRevert args dflt) + cenv_defaults_size cenv` >>
  `word_kind_extend Q (compile_call (expr_child_callback sz compile_expr) cenv ann ty RawRevert args dflt)
    (\vv. vv = StackValue ann (Lit 0w))` by
    (irule word_kind_extend_void_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty RawRevert args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann RawRevert args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Resume compile_expr_word_kind_general[general_selfdestruct_only]:
  rename1 `compile_expr cenv ty (Call ann SelfDestructTarget args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann SelfDestructTarget args dflt) + cenv_defaults_size cenv` >>
  `word_kind_extend Q (compile_call (expr_child_callback sz compile_expr) cenv ann ty SelfDestructTarget args dflt)
    (\vv. vv = StackValue ann (Lit 0w))` by
    (irule word_kind_extend_void_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty SelfDestructTarget args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann SelfDestructTarget args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Theorem word_kind_extend_ext_kwarg:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_ext_call_kwarg cfn ce ret k e) (K T)
Proof
  strip_tac >> simp[compile_ext_call_kwarg_def,LET_THM] >> IF_CASES_TAC >> simp[] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac, gen_tac >> BETA_TAC,
    (irule word_kind_extend_return >> simp[] >> NO_TAC),
    (irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (irule word_kind_extend_keep >> simp[word_kind_keep_materialize] >> NO_TAC),
    (first_assum (irule o GEN_ALL) >> simp[] >> NO_TAC)])
QED

Theorem word_kind_extend_ext_kwargs:
  !ks es. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_ext_call_kwargs cfn ce ret ks es) (K T)
Proof
  Induct >> Cases_on `es` >> simp[compile_ext_call_kwargs_def,word_kind_extend_return] >>
  rpt strip_tac >> irule word_kind_extend_bind >> simp[word_kind_extend_ext_kwarg] >>
  Cases >> simp[] >> rpt gen_tac >> irule word_kind_extend_bind >> simp[] >>
  gen_tac >> rpt (CHANGED_TAC (pairarg_tac >> simp[])) >> irule word_kind_extend_return >> simp[]
QED

Theorem word_kind_keep_gas_opt:
  word_kind_keep Q WK (K T) (\st. case opt of NONE => emit_op GAS [] st | SOME g => (g,st)) (K (K T))
Proof
  Cases_on `opt` >> simp[] >> CONV_TAC (DEPTH_CONV ETA_CONV) >>
  FIRST [irule word_kind_keep_emit_op, simp[word_kind_keep_def]]
QED

Theorem word_kind_keep_select:
  word_kind_keep Q WK (K T) (compile_select c a b) (K (K T))
Proof
  simp[builtinSimpleTheory.compile_select_def] >> keep_sequence_tac
QED

Theorem word_kind_keep_extcodesize:
  word_kind_keep Q WK (K T) (compile_extcodesize_check addr) (K (K T))
Proof
  simp[compile_extcodesize_check_def] >> keep_sequence_tac
QED

Theorem word_kind_keep_return_decode:
  word_kind_keep Q WK (K T) (compile_return_value_decode mn mx) (K (K T))
Proof
  simp[compile_return_value_decode_def,comp_ignore_bind_def] >> keep_sequence_tac >> simp[word_kind_keep_select]
QED

Theorem word_kind_keep_default_path:
  word_kind_keep Q WK (K T) (compile_default_return_path ce ret dt buf result d addr skip mn mx info) (K (K T))
Proof
  Cases_on `skip` >> simp[compile_default_return_path_def,comp_ignore_bind_def] >>
  keep_sequence_tac >> simp[word_kind_keep_store_memory,word_kind_keep_extcodesize,
    word_kind_keep_return_decode,word_kind_keep_abi_decode]
QED

Theorem word_kind_extend_external_call:
  word_kind_extend Q
    (compile_external_call_kwargs ce addr vals tys asz mid rsz mn mem static value gas skip hd d ret dt info)
    (\r. ret = NoneT ==> r = Lit 0w)
Proof
  `(\r:operand. T) = K T` by simp[FUN_EQ_THM] >>
  Cases_on `ret = NoneT` >> Cases_on `vals = []` >> Cases_on `static` >> Cases_on `skip` >> Cases_on `hd` >>
  simp[compile_external_call_kwargs_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,
    gen_tac >> BETA_TAC,
    (irule word_kind_extend_return >> simp[] >> NO_TAC),
    (irule word_kind_extend_keep >> simp[word_kind_keep_alloc_buffer,word_kind_keep_emit_op,
       word_kind_keep_emit_void,word_kind_keep_abi_payload,word_kind_keep_extcodesize,
       word_kind_keep_emit_inst_empty,word_kind_keep_fresh_label,word_kind_keep_new_block,
       word_kind_keep_return_plain,word_kind_keep_default_path,word_kind_keep_return_decode,
       word_kind_keep_abi_decode] >> NO_TAC)])
QED

Theorem word_kind_extend_external_wrap:
  word_kind_extend Q (\st. let (r,st') = compile_external_call_kwargs ce addr vals tys asz mid rsz mn mem static value gas skip hd d ret dt info st in
    if ret = NoneT then (StackValue ann r,st') else (LocatedValue ann (mk_ptr r LocMemory),st'))
    (\vv. vv_type vv = ann /\ !t u. vv <> StackValue t (Var u))
Proof
  rw[word_kind_extend_def,LET_THM] >> pairarg_tac >> gvs[vv_type_def] >>
  rename1 `compile_external_call_kwargs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ st = (result,midst)` >>
  mp_tac word_kind_extend_external_call >> simp[word_kind_extend_def] >>
  disch_then (qspecl_then [`st`,`result`,`midst`,`WK`] mp_tac) >> simp[] >>
  strip_tac >> Cases_on `ret = NoneT` >> gvs[vv_type_def] >> qexists_tac `WK'` >> simp[]
QED

Theorem word_kind_extend_extcall:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_call cfn ce ann ty (ExtCall static skip (name,tys,ret) opts) args dflt)
    (\vv. vv_type vv = ann /\ !t u. vv <> StackValue t (Var u))
Proof
  strip_tac >> CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_call_def,LET_THM] >> Cases_on `args` >> simp[] >>
  REPEAT (FIRST [
    (irule (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_external_wrap) >> NO_TAC),
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_triple_let) >> conj_tac,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_extend_let) >> conj_tac,
    gen_tac >> BETA_TAC,
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_ext_call_args >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_ext_kwargs >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >> simp[word_kind_keep_emit_inst_empty,word_kind_keep_gas_opt] >> NO_TAC),
    (rw[word_kind_extend_def] >> qexists_tac `WK` >> simp[vv_type_def] >> NO_TAC),
    CHANGED_TAC (pairarg_tac >> gvs[]),
    BasicProvers.TOP_CASE_TAC >> simp[]])
QED

Resume compile_expr_word_kind_general[general_extcall]:
  rename1 `compile_expr cenv ty (Call ann (ExtCall static skip sig opts) args dflt) cs = (vv,cs')` >>
  PairCases_on `sig` >>
  qabbrev_tac `sz = expr_size (Call ann (ExtCall static skip (sig0,sig1,sig2) opts) args dflt) + cenv_defaults_size cenv` >>
  `word_kind_extend Q (compile_call (expr_child_callback sz compile_expr) cenv ann ty (ExtCall static skip (sig0,sig1,sig2) opts) args dflt)
    (\vv. vv_type vv = ann /\ !t u. vv <> StackValue t (Var u))` by
    (irule word_kind_extend_extcall >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (ExtCall static skip (sig0,sig1,sig2) opts) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (ExtCall static skip (sig0,sig1,sig2) opts) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_extend Q (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_extend_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Theorem word_kind_keep_raw_outbuf:
  word_kind_keep Q WK (K T) (compile_raw_call_outbuf mx) (K (K T))
Proof
  Cases_on `mx > 0` >> simp[builtinSystemTheory.compile_raw_call_outbuf_def,LET_THM] >>
  keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_keep_msg_data:
  word_kind_keep Q WK (K T) compile_msg_data_to_memory (K (K T))
Proof
  simp[builtinSystemTheory.compile_msg_data_to_memory_def,compile_alloc_dynamic_def,comp_ignore_bind_def] >> keep_sequence_tac
QED

Theorem word_kind_step_raw_finish:
  word_kind_step Q (\WK st. T)
    (compile_raw_call_finish addr data len gas value ct mx rof outv outp)
    (\r WK st. mx = 0 ==> word_kind_operand WK r)
Proof
  Cases_on `ct` >> Cases_on `rof` >> Cases_on `mx` >>
  simp[builtinSystemTheory.compile_raw_call_finish_def,LET_THM,comp_ignore_bind_def] >>
  irule word_kind_step_bind_cond_word >> qexists_tac `T` >> conj_tac >>
  TRY (irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def] >> NO_TAC) >>
  gen_tac >> simp[] >>
  REPEAT (FIRST [
    irule word_kind_step_bind_plain >> conj_tac,
    gen_tac >> BETA_TAC,
    (ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_emit_op,word_kind_keep_emit_void,
       word_kind_keep_emit_inst_empty,word_kind_keep_fresh_label,word_kind_keep_new_block,
       word_kind_keep_alloc_buffer,word_kind_keep_select] >> NO_TAC),
    (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC)])
QED

Theorem word_kind_step_triple_let_extend:
  word_kind_extend Q m (K T) /\
  (!x y z. word_kind_step Q (\WK st. T) (f x y z) R) ==>
  word_kind_step Q (\WK st. T) (\st. let ((x,y,z),st') = m st in f x y z st') R
Proof
  strip_tac >>
  `((\st. let ((x,y,z),st') = m st in f x y z st') = comp_bind m (\(x,y,z). f x y z))` by
    (simp[FUN_EQ_THM,comp_bind_def] >> gen_tac >> pairarg_tac >> simp[] >> rpt (CHANGED_TAC (pairarg_tac >> simp[]))) >>
  pop_assum SUBST1_TAC >> irule word_kind_step_bind_plain >>
  conj_tac >>
  FIRST [(irule word_kind_step_extend >> simp[]), Cases >> Cases_on `r` >> simp[]]
QED

Theorem word_kind_step_raw_wrap:
  word_kind_step Q (\WK st. T)
    (\st. let (r,st') = compile_raw_call_finish addr data len gas value ct mx rof outv outp st in
       if mx = 0 then (StackValue ann r,st') else (LocatedValue ann (mk_ptr r LocMemory),st'))
    (\vv WK st. vv_type vv = ann /\ !t u. vv = StackValue t (Var u) ==> u IN WK)
Proof
  rw[word_kind_step_def,LET_THM] >> pairarg_tac >> gvs[] >>
  rename1 `compile_raw_call_finish _ _ _ _ _ _ _ _ _ _ st = (result,midst)` >>
  mp_tac word_kind_step_raw_finish >> simp[word_kind_step_def] >>
  disch_then (qspecl_then [`st`,`result`,`midst`,`WK`] mp_tac) >> simp[] >>
  strip_tac >> Cases_on `mx = 0` >> gvs[vv_type_def,word_kind_operand_def] >> qexists_tac `WK'` >> simp[] >> metis_tac[]
QED

Theorem word_kind_step_raw_call:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) /\
  (target = RawCallTarget rcf \/ target = RawCallCalldataTarget rcf) ==>
  word_kind_step Q (\WK st. T) (compile_call cfn ce ann ty target args dflt)
    (\vv WK st. vv_type vv = ann /\ !t u. vv = StackValue t (Var u) ==> u IN WK)
Proof
  strip_tac >> gvs[] >> CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >>
  simp[compile_call_def,LET_THM] >> Cases_on `args` >> simp[] >> TRY (Cases_on `t` >> simp[]) >>
  REPEAT (FIRST [
    (irule (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_raw_wrap) >> NO_TAC),
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_triple_let_extend) >> conj_tac,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_pair_let_extend) >> conj_tac,
    ho_match_mp_tac (SIMP_RULE (srw_ss()) [LET_THM] word_kind_step_let_extend) >> conj_tac,
    gen_tac >> BETA_TAC,
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_lower_value >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_ext_kwargs >> simp[] >> NO_TAC),
    (CONV_TAC (DEPTH_CONV ETA_CONV) >> irule word_kind_extend_keep >> simp[word_kind_keep_emit_op,
       word_kind_keep_emit_inst_empty,word_kind_keep_gas_opt,word_kind_keep_raw_outbuf,word_kind_keep_msg_data] >> NO_TAC),
    (rw[word_kind_step_def] >> qexists_tac `WK` >> simp[vv_type_def] >> NO_TAC)])
QED

Resume compile_expr_word_kind_general[general_rawcall]:
  rename1 `compile_expr cenv ty (Call ann (RawCallTarget rcf) args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann (RawCallTarget rcf) args dflt) + cenv_defaults_size cenv` >>
  `word_kind_step Q (\WK st. T) (compile_call (expr_child_callback sz compile_expr) cenv ann ty (RawCallTarget rcf) args dflt)
    (\vv WK st. vv_type vv = ann /\ !t u. vv = StackValue t (Var u) ==> u IN WK)` by
    (irule word_kind_step_raw_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (RawCallTarget rcf) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (RawCallTarget rcf) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q (\WK st. T) (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Resume compile_expr_word_kind_general[general_rawcalldata]:
  rename1 `compile_expr cenv ty (Call ann (RawCallCalldataTarget rcf) args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann (RawCallCalldataTarget rcf) args dflt) + cenv_defaults_size cenv` >>
  `word_kind_step Q (\WK st. T) (compile_call (expr_child_callback sz compile_expr) cenv ann ty (RawCallCalldataTarget rcf) args dflt)
    (\vv WK st. vv_type vv = ann /\ !t u. vv = StackValue t (Var u) ==> u IN WK)` by
    (irule word_kind_step_raw_call >> simp[] >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (RawCallCalldataTarget rcf) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (RawCallCalldataTarget rcf) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q (\WK st. T) (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def,vv_type_def]
QED

Theorem word_kind_step_create_result:
  word_kind_step Q (\WK st. P ==> word_kind_operand WK v)
    (compile_check_create_result v rof) (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `rof` >> simp[builtinCreateTheory.compile_check_create_result_def,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_step_bind_plain >> conj_tac, gen_tac >> BETA_TAC,
    (ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_emit_op,word_kind_keep_emit_void,
      word_kind_keep_emit_inst_empty,word_kind_keep_fresh_label,word_kind_keep_new_block,word_kind_keep_alloc_buffer] >> NO_TAC),
    (irule word_kind_step_return >> simp[] >> NO_TAC)])
QED

Theorem word_kind_step_create_dispatch:
  word_kind_step Q (\WK st. T) (compile_create_dispatch code_op len value salt rof)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `salt` >> simp[builtinCreateTheory.compile_create_dispatch_def] >>
  irule word_kind_step_bind_cond_word >> qexists_tac `P` >> simp[word_kind_step_create_result] >>
  irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def]
QED

Theorem word_kind_keep_create_proxy:
  word_kind_keep Q WK (K T) (compile_create_proxy_buf target) (K (K T))
Proof
  simp[builtinCreateTheory.compile_create_proxy_buf_def,comp_ignore_bind_def] >> keep_sequence_tac >> simp[word_kind_keep_alloc_buffer]
QED

Theorem word_kind_keep_blueprint_check:
  word_kind_keep Q WK (K T) (compile_create_blueprint_check lit target off) (K (K T))
Proof
  Cases_on `lit` >> simp[builtinCreateTheory.compile_create_blueprint_check_def,comp_ignore_bind_def] >> keep_sequence_tac
QED

val create_tail_tac = REPEAT (FIRST [
  (irule word_kind_step_bind_cond_word >> qexists_tac `P` >> conj_tac >>
   FIRST [irule word_kind_step_emit_cond_word >> simp[is_pointer_preserving_op_def],
          gen_tac >> simp[] >> irule word_kind_step_create_result] >> NO_TAC),
  irule word_kind_step_bind_plain >> conj_tac,
  gen_tac >> BETA_TAC,
  (ho_match_mp_tac word_kind_step_keep_under >> simp[word_kind_keep_emit_op,word_kind_keep_emit_void,
     word_kind_keep_copy_dynamic,word_kind_keep_return_plain] >> NO_TAC)]);

Theorem word_kind_step_create_copy:
  word_kind_step Q (\WK st. T) (compile_create_copy target value salt rof)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `salt` >> simp[builtinCreateTheory.compile_create_copy_def,LET_THM,comp_ignore_bind_def,compile_alloc_dynamic_def] >> create_tail_tac
QED

Theorem word_kind_step_blueprint_append:
  word_kind_step Q (\WK st. T) (compile_create_blueprint_append target value salt off code_sz code_op len rof)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  Cases_on `salt` >> Cases_on `len = Lit 0w` >>
  simp[builtinCreateTheory.compile_create_blueprint_append_def,comp_ignore_bind_def,compile_alloc_dynamic_def] >> create_tail_tac
QED

Theorem word_kind_extend_create_salt:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_create_salt cfn ce salt) (K T)
Proof
  strip_tac >> Cases_on `salt` >> simp[compile_create_salt_def,word_kind_extend_return] >>
  irule word_kind_extend_bind >> simp[word_kind_extend_lower_value,word_kind_extend_return]
QED

Theorem word_kind_extend_create_ctor:
  !es. (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
    word_kind_extend Q (compile_create_ctor_args cfn ce es) (K T)
Proof
  Induct >> simp[compile_create_ctor_args_def,word_kind_extend_return] >>
  rpt strip_tac >> irule word_kind_extend_bind >> simp[] >>
  gen_tac >> BETA_TAC >> irule word_kind_extend_bind >> conj_tac >>
  FIRST [(irule word_kind_extend_keep >> simp[word_kind_keep_snapshot]),
    gen_tac >> BETA_TAC >> irule word_kind_extend_bind >> simp[word_kind_extend_return]]
QED

Theorem word_kind_keep_create_snapshot:
  word_kind_keep Q WK (K T) (compile_create_snapshot ce vv ty) (K (K T))
Proof
  simp[compile_create_snapshot_def,LET_THM,comp_ignore_bind_def] >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_alloc_buffer] >> gen_tac >>
  irule word_kind_keep_bind_plain >> simp[word_kind_keep_return_plain] >>
  Cases_on `vv_location vv` >> simp[] >> TRY (Cases_on `x` >> simp[]) >>
  simp[compile_slot_to_memory_def,compile_word_copy_loop_def,compile_word_copy_loop_op_def] >>
  keep_sequence_tac >> simp[word_kind_keep_word_copy_loop,word_kind_keep_imm_copy,word_kind_keep_copy_dynamic]
QED

Theorem word_kind_extend_blueprint_args:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (compile_create_blueprint_args cfn ce raw later args) (K T)
Proof
  strip_tac >> Cases_on `raw` >> Cases_on `args` >> simp[compile_create_blueprint_args_def,LET_THM,comp_ignore_bind_def,word_kind_extend_return] >>
  TRY (Cases_on `t` >> simp[]) >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac, gen_tac >> BETA_TAC,
    (irule word_kind_extend_return >> simp[] >> NO_TAC),
    (irule word_kind_extend_create_ctor >> simp[] >> NO_TAC),
    (first_assum (irule o GEN_ALL) >> simp[] >> NO_TAC),
    (irule word_kind_extend_keep >> simp[word_kind_keep_emit_op,word_kind_keep_emit_inst_empty,
      word_kind_keep_alloc_buffer,word_kind_keep_snapshot,word_kind_keep_unwrap,word_kind_keep_abi_payload] >> NO_TAC)])
QED

Theorem word_kind_extend_create_data:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q
    (if es = [] then comp_return (data,len)
     else comp_bind (compile_create_ctor_args cfn ce es) (\vals.
          comp_bind (compile_alloc_buffer (maxlen+abisz)) (\buf.
          comp_bind (compile_copy_memory_dynamic buf.buf_operand data len) (\_.
          comp_bind (emit_op ADD [buf.buf_operand;len]) (\dst.
          comp_bind (compile_abi_encode_values_to_buf ce dst (ZIP (vals,tys))) (\n.
          comp_bind (emit_op ADD [len;n]) (\total.
          comp_return (buf.buf_operand,total)))))))) (K T)
Proof
  strip_tac >> IF_CASES_TAC >> simp[] >>
  REPEAT (FIRST [irule word_kind_extend_bind >> conj_tac,gen_tac >> BETA_TAC,
    (irule word_kind_extend_return >> simp[] >> NO_TAC),
    (irule word_kind_extend_create_ctor >> simp[] >> NO_TAC),
    (irule word_kind_extend_keep >> simp[word_kind_keep_alloc_buffer,word_kind_keep_copy_dynamic,
        word_kind_keep_emit_op,word_kind_keep_abi_payload] >> NO_TAC)])
QED

Theorem word_kind_step_raw_create:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_step Q (\WK st. T) (compile_raw_create cfn ce bytecode value es salt rof)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  strip_tac >> simp[compile_raw_create_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_step_bind_plain >> conj_tac, gen_tac >> BETA_TAC,
    (irule word_kind_step_create_dispatch >> NO_TAC),
    (irule word_kind_step_extend >> simp[] >>
      FIRST [irule word_kind_extend_lower_value >> simp[],
             irule word_kind_extend_create_salt >> simp[],
             irule word_kind_extend_create_data >> simp[],
             irule word_kind_extend_keep >> simp[word_kind_keep_create_snapshot,word_kind_keep_emit_op],
             first_assum (irule o GEN_ALL) >> simp[]] >> NO_TAC),
    CHANGED_TAC (pairarg_tac >> simp[])])
QED

Theorem word_kind_extend_create_offset:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_extend Q (case offset_e of Literal _ (IntL i) => comp_return (Lit (i2w i))
                                    | _ => lower_value cfn ce (expr_type e) e) (K T)
Proof
  strip_tac >> Cases_on `offset_e` >> simp[word_kind_extend_lower_value] >>
  Cases_on `l` >> simp[word_kind_extend_lower_value,word_kind_extend_return]
QED

Theorem word_kind_step_create_call:
  (!e ct. word_kind_extend Q (cfn ce ct e) (K T)) ==>
  word_kind_step Q (\WK st. T) (compile_create_call cfn ce ck has_salt rof args)
    (\r WK st. P ==> word_kind_operand WK r)
Proof
  strip_tac >> Cases_on `args` >> simp[compile_create_call_def] >>
  TRY (Cases_on `t` >> simp[]) >> TRY (Cases_on `ck`) >> TRY (Cases_on `has_salt`) >>
  simp[compile_create_call_def,LET_THM,comp_ignore_bind_def] >>
  REPEAT (FIRST [
    (irule word_kind_step_raw_create >> simp[] >> NO_TAC),
    (irule word_kind_step_create_dispatch >> NO_TAC),
    (irule word_kind_step_create_copy >> NO_TAC),
    (irule word_kind_step_blueprint_append >> NO_TAC),
    irule word_kind_step_bind_plain >> conj_tac,gen_tac >> BETA_TAC,
    (irule word_kind_step_return >> simp[word_kind_operand_def] >> NO_TAC),
    (irule word_kind_step_extend >> simp[] >> FIRST [
      irule word_kind_extend_create_salt >> simp[],
      irule word_kind_extend_blueprint_args >> simp[],
      irule word_kind_extend_create_offset >> simp[],
      irule word_kind_extend_lower_value >> simp[],
      irule word_kind_extend_keep >> simp[word_kind_keep_create_proxy,word_kind_keep_blueprint_check,
        word_kind_keep_emit_inst_empty]] >> NO_TAC),
    CHANGED_TAC (pairarg_tac >> simp[]),
    IF_CASES_TAC >> simp[]])
QED

Resume compile_expr_word_kind_general[general_create]:
  rename1 `compile_expr cenv ty (Call ann (CreateTarget ck hs rof other) args dflt) cs = (vv,cs')` >>
  qabbrev_tac `sz = expr_size (Call ann (CreateTarget ck hs rof other) args dflt) + cenv_defaults_size cenv` >>
  `word_kind_step Q (\WK st. T) (compile_call (expr_child_callback sz compile_expr) cenv ann ty (CreateTarget ck hs rof other) args dflt)
    (\vv WK st. is_word_type ann ==> is_word_type (vv_type vv) /\ !t u. vv = StackValue t (Var u) ==> u IN WK)` by
    (CONV_TAC (RATOR_CONV (RAND_CONV (REWR_CONV (GSYM ETA_THM)))) >> simp[compile_call_def] >>
     irule word_kind_step_stack_val >> simp[] >> irule word_kind_step_create_call >> rpt gen_tac >>
     irule word_kind_extend_callback_total >> qunabbrev_tac `sz` >>
     qpat_x_assum `!e ce ct st. _ ==> _` mp_tac >> simp[arithmeticTheory.ADD_COMM]) >>
  `compile_call (expr_child_callback sz compile_expr) cenv ann ty (CreateTarget ck hs rof other) args dflt cs = (vv,cs')` by
    (qpat_x_assum `compile_expr cenv ty (Call ann (CreateTarget ck hs rof other) args dflt) cs = _` mp_tac >>
     simp[Once (cj 1 compile_expr_raw_def), compile_expr_body_def, expr_type_def, Abbr`sz`] >>
     CONV_TAC (DEPTH_CONV ETA_CONV) >> simp[]) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  qpat_x_assum `word_kind_step Q _ (compile_call _ _ _ _ _ _ _) _` mp_tac >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`cs`,`vv`,`cs'`,`WK`] mp_tac) >>
  simp[] >> strip_tac >> rename1 `word_kind_extension Q cs WK cs' Wout` >> qexists_tac `Wout` >>
  gvs[expr_type_def]
QED

Finalise compile_expr_word_kind_general

Theorem compile_expr_word_kind_mutual:
  (!cenv ty e cs. !env vv cs' Q WK.
    well_typed_expr env e /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_expr cenv ty e cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type (expr_type e) ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty bi args cs. !env vv cs' Q WK.
    well_typed_expr env (Builtin ann bi args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_builtin_dispatch cenv ann ty bi args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK'))) /\
  (!cenv ann ty tb ret_ty args cs. !env vv cs' Q WK.
    well_typed_expr env (TypeBuiltin ann tb ret_ty args) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    compile_type_builtin_dispatch cenv ann ty tb ret_ty args cs = (vv, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type ann ==>
           is_word_type (vv_type vv) /\
           (!t u. vv = StackValue t (Var u) ==> u IN WK')))
Proof
  mp_tac compile_expr_word_kind_mutual_from_general >> simp[compile_expr_word_kind_general]
QED

Theorem lower_value_word_kind:
  !env cenv ty e cs op cs' Q WK.
    well_typed_expr env e /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    lower_value compile_expr cenv ty e cs = (op, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          (is_word_type (expr_type e) ==> !u. op = Var u ==> u IN WK')
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `lower_value _ _ _ _ _ = _` mp_tac >> simp[lower_value_def,comp_bind_def] >>
  Cases_on `compile_expr cenv ty e cs` >>
  rename1 `compile_expr cenv ty e cs = (vv,mid)` >> simp[] >> strip_tac >>
  mp_tac (cj 1 compile_expr_word_kind_mutual) >>
  disch_then (qspecl_then [`cenv`,`ty`,`e`,`cs`,`env`,`vv`,`mid`,`Q`,`WK`] mp_tac) >> simp[] >>
  impl_tac >- metis_tac[] >> strip_tac >> rename1 `word_kind_extension Q cs WK mid WM` >>
  `word_kind_extension Q mid WM mid WM` by (fs[word_kind_extension_def] >> metis_tac[]) >>
  mp_tac (Q.INST [`P` |-> `is_word_type (expr_type e)`, `vv` |-> `vv`, `cenv` |-> `cenv`, `Q` |-> `Q`] word_kind_step_unwrap) >>
  simp[word_kind_step_def] >> disch_then (qspecl_then [`mid`,`op`,`cs'`,`WM`] mp_tac) >> simp[] >>
  strip_tac >> rename1 `word_kind_extension Q mid WM cs' Wout` >>
  `cs.cs_next_var <= mid.cs_next_var` by metis_tac[compile_expr_grows] >>
  qexists_tac `Wout` >> conj_tac >- metis_tac[word_kind_extension_trans] >>
  fs[word_kind_operand_def] >> metis_tac[]
QED

Theorem compile_expr_word_value_word_kind:
  !env cenv e cs op cs' Q WK.
    well_typed_expr env e /\ is_word_type (expr_type e) /\
    (!id t. FLOOKUP env.var_types id = SOME t ==>
       well_formed_type env.type_defs t) /\
    (!fid sig. FLOOKUP env.fn_sigs fid = SOME sig ==>
       cenv.ce_func_return_type (nsid_to_string fid) = sig.ret_ty) /\
    lower_value compile_expr cenv (expr_type e) e cs = (op, cs') /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==>
           not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. WK SUBSET WK' /\ word_kind_closed Q (state_insts cs') WK' /\
          (!v. v IN WK' ==> not_fresh_at cs' v) /\
          (!i x. MEM i (state_insts cs') /\ MEM x i.inst_outputs ==>
                 not_fresh_at cs' x) /\
          (!u. u IN WK' /\ u NOTIN WK ==>
             ?n. cs.cs_next_var <= n /\ n < cs'.cs_next_var /\
                 u = "%" ++ toString n) /\
          (!u. op = Var u ==> u IN WK')
Proof
  mp_tac compile_expr_word_value_word_kind_from_general >> simp[compile_expr_word_kind_general]
QED


(* The dynamic for-range condition emitter. *)
Triviality word_kind_keep_range_checks:
  word_kind_keep Q WK (K T)
    (compile_range_bound_checks start_op end_op rounds bound is_signed) (K (K T))
Proof
  Cases_on `is_signed` >> simp[compile_range_bound_checks_def,comp_ignore_bind_def] >>
  keep_plain_tac
QED

Triviality word_kind_step_range_cond_tail:
  word_kind_step Q
    (\WK st. not_fresh_at st counter_var /\ counter_var IN WK /\ word_kind_operand WK start_op)
    (comp_ignore_bind (emit_inst ASSIGN [start_op] [counter_var])
      (comp_ignore_bind
         (compile_range_bound_checks start_op end_op rounds bound is_signed)
      (comp_bind (emit_op ADD [start_op; rounds]) (\end_val.
         comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
         (comp_ignore_bind (new_block cond_lbl)
            (emit_op EQ [Var counter_var; end_val]))))))
    (\v WK st. counter_var IN WK)
Proof
  simp[Once comp_ignore_bind_def] >>
  irule word_kind_step_bind >>
  qexists_tac `\v WK st. not_fresh_at st counter_var /\ counter_var IN WK` >>
  reverse conj_tac
  >- (mp_tac (Q.INST [`P` |-> `T`,`x` |-> `counter_var`,`op` |-> `start_op`]
                    word_kind_step_assign_tracked) >> simp[]) >>
  gen_tac >> BETA_TAC >>
  irule word_kind_step_conseq >>
  qexistsl_tac [`\WK st. not_fresh_at st counter_var /\ counter_var IN WK`,
                `\v WK st. not_fresh_at st counter_var /\ counter_var IN WK`] >>
  simp[] >>
  ho_match_mp_tac (SIMP_RULE (srw_ss()) []
    (Q.INST [`P` |-> `T`] word_kind_step_keep_tracked)) >> gen_tac >>
  simp[comp_ignore_bind_def] >>
  REPEAT (FIRST [irule word_kind_keep_bind_plain >> conj_tac,
                 gen_tac >> BETA_TAC,
                 irule word_kind_keep_range_checks,
                 irule word_kind_keep_emit_op,
                 irule word_kind_keep_new_block,
                 simp[word_kind_keep_emit_inst_empty]])
QED

Triviality range_cond_new_eq:
  comp_bind fresh_var (\counter_var.
      comp_ignore_bind (emit_inst ASSIGN [start_op] [counter_var])
      (comp_ignore_bind
         (compile_range_bound_checks start_op end_op rounds bound is_signed)
      (comp_bind (emit_op ADD [start_op; rounds]) (\end_val.
         comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
         (comp_ignore_bind (new_block cond_lbl)
            (emit_op EQ [Var counter_var; end_val])))))) cs = (done_op, cs') /\
  MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
  i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
  u = "%" ++ toString cs.cs_next_var
Proof
  Cases_on `is_signed` >>
  simp[compile_range_bound_checks_def,comp_bind_def,comp_ignore_bind_def,
       comp_return_def,emit_op_def,emit_void_def,emit_inst_def,fresh_var_def,
       fresh_id_def,emit_def,new_block_def,LET_THM,state_insts_def,all_blocks_def,
       MAP_APPEND,FLAT_APPEND,mk_inst_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem compile_for_range_cond_word_kind_eq:
  !start_op end_op rounds bound is_signed cond_lbl cs done_op cs' Q WK.
    comp_bind fresh_var (\counter_var.
      comp_ignore_bind (emit_inst ASSIGN [start_op] [counter_var])
      (comp_ignore_bind
         (compile_range_bound_checks start_op end_op rounds bound is_signed)
      (comp_bind (emit_op ADD [start_op; rounds]) (\end_val.
         comp_ignore_bind (emit_inst JMP [Label cond_lbl] [])
         (comp_ignore_bind (new_block cond_lbl)
            (emit_op EQ [Var counter_var; end_val])))))) cs = (done_op, cs') /\
    (!u. start_op = Var u ==> u IN WK) /\
    (!v. v IN WK ==> not_fresh_at cs v) /\
    (!i x. MEM i (state_insts cs) /\ MEM x i.inst_outputs ==> not_fresh_at cs x) /\
    word_kind_closed Q (state_insts cs) WK ==>
    ?WK'. word_kind_extension Q cs WK cs' WK' /\
          !i u w. MEM i (state_insts cs') /\ ~MEM i (state_insts cs) /\
                  i.inst_opcode = EQ /\ i.inst_operands = [Var u; Var w] ==>
                  u IN WK' \/ w IN WK'
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `word_kind_extension Q cs WK cs WK` by metis_tac[word_kind_extension_refl] >>
  Cases_on `fresh_var cs` >>
  rename1 `fresh_var cs = (counter,mid)` >>
  `?Wmid. word_kind_extension Q cs WK mid Wmid /\ cs.cs_next_var <= mid.cs_next_var /\
     not_fresh_at mid counter /\ counter IN Wmid` by
    (mp_tac (Q.INST [`P` |-> `T`] word_kind_step_fresh_tracked) >>
     simp[word_kind_step_def] >> metis_tac[]) >>
  `word_kind_operand Wmid start_op /\ word_kind_extension Q mid Wmid mid Wmid` by
    (fs[word_kind_extension_def,word_kind_operand_def,SUBSET_DEF] >> metis_tac[]) >>
  qpat_assum `comp_bind fresh_var _ cs = _` (mp_tac o SRULE [comp_bind_def]) >>
  simp[] >> strip_tac >>
  mp_tac (Q.INST [`counter_var` |-> `counter`]
                 word_kind_step_range_cond_tail) >>
  simp[word_kind_step_def] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  qexists_tac `WK'` >> conj_tac >- metis_tac[word_kind_extension_trans] >>
  rpt gen_tac >> strip_tac >> drule_all range_cond_new_eq >>
  gvs[fresh_var_def]
QED
