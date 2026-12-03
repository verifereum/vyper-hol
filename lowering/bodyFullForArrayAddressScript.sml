(* Arithmetic at a reached non-slot array cursor. The capture operand is
   preserved through index and header arithmetic and supplies provenance
   at the final ADD. *)
Theory bodyFullForArrayAddress
Ancestors
  bodyFullStoreSlotsAddresses typedCopyOriginPtrBase fragGasOriginPtrLoop
  fragExec compileEnv exprLoweringProps loweringStateRelDefs freshWrites
  ptrDiscipline typedMemoryCopy venomState venomInst venomExecSemantics
  finite_map words bodyPtrMakeArrayCopyStateFrame exprSimProps loweringPosts

Theorem array_address_binop[local]:
  emit_op opc [l;r] a = (oper,b) /\ fn_has_code a b fn /\
  (opc = MUL /\ w = x*y \/ opc = ADD /\ w = x+y) /\
  eval_operand l s = SOME x /\ eval_operand r s = SOME y /\
  op_taint tn l = {} /\ op_taint tn r = {} /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\ ~s.vs_halted /\
  s.vs_current_bb = a.cs_current_bb /\ s.vs_inst_idx = LENGTH a.cs_current_insts ==>
  ?out t J u.
    oper = Var out /\ not_fresh_at b out /\
    eval_operand oper t = SOME w /\ op_taint u oper = {} /\
    op_prov J oper = (if opc = ADD then first_prov G [l;r] else NONE) /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,J,u)) /\
    t.vs_current_bb = b.cs_current_bb /\ t.vs_inst_idx = LENGTH b.cs_current_insts /\
    ~t.vs_halted /\ allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    t.vs_memory = s.vs_memory /\ t.vs_alloca_next = s.vs_alloca_next /\
    (!off len. typed_copy_state_frame a off len s t) /\
    u.t_mem = tn.t_mem /\ u.t_imm = tn.t_imm /\
    u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
    (!p. not_fresh_at a p ==> FLOOKUP J p = FLOOKUP G p /\
       op_taint u (Var p) = op_taint tn (Var p)) /\
    (!p. op_taint tn (Var p) = {} ==> op_taint u (Var p) = {})
Proof
  DISCH_THEN (map_every assume_tac o CONJUNCTS) >>
  drule_all store_address_binop_uniform >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`] strip_assume_tac) >>
  `opc = MUL \/ opc = ADD` by metis_tac[] >>
  `!off len. typed_copy_state_frame a off len s t` by
    simp[typed_copy_state_frame_def,typed_copy_frame_def, update_var_def,
         venom_state_component_equality] >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp t` by
    metis_tac[typed_copy_state_frame_allocas_below_fmp] >>
  `op_prov Gf (Var out) = (if opc = ADD then first_prov G [l;r] else NONE)` by
    (qpat_assum `Gf = _` SUBST1_TAC >>
     gvs[op_prov_def, step_prov_def, mk_inst_def, out_prov_def,
         set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
     Cases_on `first_prov G [l;r]` >> simp[FLOOKUP_DRESTRICT,FLOOKUP_UPDATE]) >>
  `!p. op_taint tn (Var p) = {} ==> op_taint tf (Var p) = {}` by
    (rpt strip_tac >> Cases_on `p = out` >- metis_tac[] >>
     qpat_assum `tf = _` SUBST1_TAC >>
     metis_tac[typed_copy_origin_ptr_binop_ghost_frame]) >>
  qexistsl [`out`,`t`,`Gf`,`tf`] >>
  qpat_assum `oper = Var out` SUBST_ALL_TAC >>
  qpat_x_assum `Gf = _` kall_tac >> qpat_x_assum `tf = _` kall_tac >>
  qpat_x_assum `t = _` kall_tac >> simp[]
QED

Theorem array_address_saved_operand[local]:
  typed_copy_state_frame a off len s t /\
  (!p. not_fresh_at a p ==> FLOOKUP J p = FLOOKUP G p /\
       op_taint u (Var p) = op_taint tn (Var p)) /\
  (!p. oper = Var p ==> not_fresh_at a p) /\ t.vs_labels = s.vs_labels ==>
  eval_operand oper t = eval_operand oper s /\
  op_prov J oper = op_prov G oper /\ op_taint u oper = op_taint tn oper
Proof
  Cases_on `oper` >> fs[typed_copy_state_frame_def,eval_operand_def,
    op_prov_def,op_taint_def] >> metis_tac[]
QED

Theorem array_address_compose[local]:
  (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,J,u)) /\
  (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (t,J,u) [] (OK z,Gz,v)) /\
  (!off len. typed_copy_state_frame a off len s t) /\
  (!off len. typed_copy_state_frame b off len t z) /\ ci_mono a b /\
  (!p. not_fresh_at a p ==> FLOOKUP J p = FLOOKUP G p /\
    op_taint u (Var p) = op_taint tn (Var p)) /\
  (!p. not_fresh_at b p ==> FLOOKUP Gz p = FLOOKUP J p /\
    op_taint v (Var p) = op_taint u (Var p)) /\
  (!p. op_taint tn (Var p) = {} ==> op_taint u (Var p) = {}) /\
  (!p. op_taint u (Var p) = {} ==> op_taint v (Var p) = {}) ==>
  (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK z,Gz,v)) /\
  (!off len. typed_copy_state_frame a off len s z) /\
  (!p. not_fresh_at a p ==> FLOOKUP Gz p = FLOOKUP G p /\
    op_taint v (Var p) = op_taint tn (Var p)) /\
  (!p. op_taint tn (Var p) = {} ==> op_taint v (Var p) = {})
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  conj_tac >- (gen_tac >> irule gas_origin_ptr_path_trans >> metis_tac[]) >>
  conj_tac >- (rpt gen_tac >> irule typed_copy_state_frame_trans >>
    qexists_tac `t` >> simp[] >> irule typed_copy_state_frame_mono >>
    qexists_tac `b` >> simp[]) >>
  conj_tac >- (rpt strip_tac >> `not_fresh_at b p` by metis_tac[not_fresh_at_mono,ci_mono_def] >> metis_tac[]) >>
  metis_tac[]
QED

Theorem array_address_scaled_offset[local]:
  emit_op MUL [Var idx;Lit (n2w stride)] sa = (offOp,sm) /\
  (if dyn then emit_op ADD [Lit 32w;offOp] sm = (sumOp,sn)
   else sumOp = offOp /\ sn = sm) /\ fn_has_code sa sn fn /\
  lookup_var idx s = SOME (n2w k) /\ op_taint tn (Var idx) = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?t J u.
    eval_operand sumOp t = SOME (n2w ((if dyn then 32 else 0)+k*stride)) /\
    op_taint u sumOp = {} /\ op_prov J sumOp = NONE /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,J,u)) /\
    t.vs_current_bb = sn.cs_current_bb /\ t.vs_inst_idx = LENGTH sn.cs_current_insts /\
    ~t.vs_halted /\ allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    t.vs_memory = s.vs_memory /\ t.vs_alloca_next = s.vs_alloca_next /\
    (!off len. typed_copy_state_frame sa off len s t) /\
    u.t_mem = tn.t_mem /\ u.t_imm = tn.t_imm /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
    (!p. not_fresh_at sa p ==> FLOOKUP J p = FLOOKUP G p /\
       op_taint u (Var p) = op_taint tn (Var p)) /\
    (!p. op_taint tn (Var p) = {} ==> op_taint u (Var p) = {})
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ci_mono sa sm /\ cs_extends sa sm /\ cs_extends sm sn` by
    (Cases_on `dyn` >> fs[] >> metis_tac[typed_copy_emit_op_mono,ci_mono_def,cs_extends_refl]) >>
  `fn_has_code sa sm fn /\ fn_has_code sm sn fn` by metis_tac[fn_has_code_split] >>
  mp_tac (array_address_binop |> Q.INST [`opc` |-> `MUL`,
    `l` |-> `Var idx`, `r` |-> `Lit (n2w stride)`,
    `x` |-> `n2w k`, `y` |-> `n2w stride`, `w` |-> `n2w (k*stride)`,
    `a` |-> `sa`, `b` |-> `sm`, `oper` |-> `offOp`]) >>
  impl_tac >- simp[eval_operand_def,op_taint_def,wordsTheory.word_mul_n2w] >>
  strip_tac >>
  reverse (Cases_on `dyn`) >-
    (qexistsl [`t`,`J`,`u`] >> gvs[]) >>
  fs[] >>
  mp_tac (array_address_binop |> Q.INST [`opc` |-> `ADD`,
    `l` |-> `Lit 32w`, `r` |-> `offOp`, `x` |-> `32w`,
    `y` |-> `n2w (k*stride)`, `w` |-> `32w + n2w (k*stride)`,
    `a` |-> `sm`, `b` |-> `sn`, `oper` |-> `sumOp`,
    `s` |-> `t`, `G` |-> `J`, `tn` |-> `u`]) >>
  impl_tac >- (simp[] >> simp[eval_operand_def,op_taint_def]) >>
  disch_then (qx_choosel_then [`hdr`,`z`,`Gz`,`v`] strip_assume_tac) >>
  drule_all array_address_compose >> strip_tac >>
  qexistsl [`z`,`Gz`,`v`] >>
  fs[wordsTheory.word_add_n2w,first_prov_def,op_prov_def]
QED

Theorem for_nonslot_array_address_cursor:
  emit_op MUL [Var idx;Lit (n2w stride)] sa = (offOp,sm) /\
  (if dyn then emit_op ADD [Lit 32w;offOp] sm = (sumOp,sn)
   else sumOp = offOp /\ sn = sm) /\
  emit_op ADD [arr_op;sumOp] sn = (addr,sc) /\ fn_has_code sa sc fn /\
  lookup_var idx s = SOME (n2w k) /\ eval_operand arr_op s = SOME bw /\
  (!p. arr_op = Var p ==> not_fresh_at sa p) /\
  op_taint tn (Var idx) = {} /\ op_taint tn arr_op = {} /\
  allocas_from lo s /\ (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
  ~s.vs_halted /\ s.vs_current_bb = sa.cs_current_bb /\
  s.vs_inst_idx = LENGTH sa.cs_current_insts ==>
  ?out t J u.
    addr = Var out /\ not_fresh_at sc out /\
    lookup_var out t = SOME (bw + n2w ((if dyn then 32 else 0)+k*stride)) /\
    op_taint u (Var out) = {} /\ op_prov J (Var out) = op_prov G arr_op /\
    (!D. gas_origin_ptr_path (D,lo,explicit,ctx,fn,PG) (s,G,tn) [] (OK t,J,u)) /\
    t.vs_current_bb = sc.cs_current_bb /\ t.vs_inst_idx = LENGTH sc.cs_current_insts /\
    ~t.vs_halted /\ allocas_from lo t /\ (ctx_has_dalloca ctx ==> allocas_below_fmp t) /\
    t.vs_memory = s.vs_memory /\ t.vs_alloca_next = s.vs_alloca_next /\
    (!off len. typed_copy_state_frame sa off len s t) /\
    u.t_mem = tn.t_mem /\ u.t_imm = tn.t_imm /\ u.t_stor = tn.t_stor /\ u.t_trans = tn.t_trans /\
    (!p. not_fresh_at sa p ==> FLOOKUP J p = FLOOKUP G p /\
       op_taint u (Var p) = op_taint tn (Var p)) /\
    (!p. op_taint tn (Var p) = {} ==> op_taint u (Var p) = {})
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ci_mono sa sn /\ cs_extends sa sn /\ cs_extends sn sc` by
    (Cases_on `dyn` >> fs[] >>
     metis_tac[typed_copy_emit_op_mono,ci_mono_def,ci_mono_trans,cs_extends_trans]) >>
  `fn_has_code sa sn fn /\ fn_has_code sn sc fn` by metis_tac[fn_has_code_split] >>
  drule_all array_address_scaled_offset >>
  disch_then (qspecl_then [`explicit`,`PG`,`G`] strip_assume_tac) >>
  `typed_copy_state_frame sa 0 0 s t` by simp[] >>
  `t.vs_labels = s.vs_labels` by
    (qpat_assum `typed_copy_state_frame sa 0 0 s t`
       (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
     qpat_assum `_ = s` (mp_tac o REWRITE_RULE [venom_state_component_equality]) >> simp[]) >>
  `eval_operand arr_op t = SOME bw /\ op_taint u arr_op = {} /\ op_prov J arr_op = op_prov G arr_op` by
    (drule_all array_address_saved_operand >> simp[]) >>
  drule_all (array_address_binop |> Q.INST [`opc` |-> `ADD`, `w` |-> `x+y`] |> SRULE []) >>
  disch_then (qspecl_then [`explicit`,`PG`,`J`] (qx_choosel_then [`out`,`z`,`Gz`,`v`] strip_assume_tac)) >>
  drule_all array_address_compose >> strip_tac >>
  qexistsl [`out`,`z`,`Gz`,`v`] >>
  qpat_x_assum `addr = Var out` SUBST_ALL_TAC >>
  simp[GSYM eval_operand_def,first_prov_def] >> Cases_on `op_prov G arr_op` >> gvs[]
QED

(* The address calculation does not inspect the storage horizon. Its
   state relation and ghost frame can be specialized after choosing the
   concrete endpoint, with no change of witnesses. *)
Theorem for_nonslot_array_address_state_rel:
  typed_copy_state_frame sa 0 0 s t /\ t.vs_memory = s.vs_memory /\
  local_ptrs_reserved c sa /\ stmt_state_rel H ctx fn c cx es s ==>
  stmt_state_rel H ctx fn c cx es t
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `typed_copy_state_frame _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [typed_copy_state_frame_def]) >>
  `t = (s with vs_vars := t.vs_vars) with
    <|vs_prev_bb := t.vs_prev_bb; vs_current_bb := t.vs_current_bb;
      vs_inst_idx := t.vs_inst_idx|>` by
    (qpat_assum `_ = s` (mp_tac o REWRITE_RULE [venom_state_component_equality]) >>
     simp[venom_state_component_equality]) >>
  `!p. lookup_var p (s with vs_vars := t.vs_vars) = lookup_var p t` by
    simp[lookup_var_def] >>
  qpat_x_assum `t = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
  simp[bodyPtrMakeArrayCopyStateFrameTheory.literal_stmt_state_rel_cursor] >>
  irule exprSimPropsTheory.stmt_state_rel_vars_frame >> simp[] >>
  rpt strip_tac >>
  qpat_x_assum `local_ptrs_reserved c sa` (strip_assume_tac o REWRITE_RULE [local_ptrs_reserved_def]) >>
  metis_tac[lookup_var_def]
QED
