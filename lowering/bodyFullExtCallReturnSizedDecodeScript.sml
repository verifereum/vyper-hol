(* Discharge the return decoder interval, before any emitted join jump. *)
Theory bodyFullExtCallReturnSizedDecode
Ancestors
  bodyFullExtCallReturnDecoderEntry bodyFullExtCallReturnDecodedPost
  abiValidAllocatedContract abiMalformedRecursiveInterface abiDecodePtrMemberFrame
  abiDecodeRejectJoint[qualified] exprLoweringProps[qualified] unitShapeDefs
  bodyExtReturnLayoutMods stateRelProj fragGasOriginPtr fragGasPathMem
  bodyPtrDefs loweringPosts loweringStateRelDefs[qualified,ignore_grammar]
  ptrDiscipline compileEnv exprLowering vyperStorageFootprint vyperABIValid
  vyperABI vyperAST vyperState venomState venomMemDefs words finite_map pred_set list
  exprSimHypsDefs[qualified] decodeAbortDefs

Theorem extcall_return_decoder_is_tuple[local]:
  ?fields. (if needs_external_call_wrap ty then TupleT [ty] else ty) = TupleT fields
Proof
  Cases_on `ty` >> simp[needs_external_call_wrap_def] >>
  IF_CASES_TAC >> simp[]
QED

Theorem extcall_return_sized_decode_mode:
  (!H0 ce env sf ty tv v ctx func cenv cx es st en source hi output
    B L xs p d dstid live ceiling s G tn lo PG.
    abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
      st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s /\
    abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
    abi_decode_end_operand G tn (Var source) hi /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
        d (type_memory_bytes ce ty) s u /\
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn')) /\
      ptr_covers G' tn' output u (type_memory_bytes ce ty) /\
      abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
      (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
         val_in_memory tv v d mem) /\
      (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
         FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
      tn'.t_imm = tn.t_imm /\
      (!a. ~(d <= a /\ a < d+type_memory_bytes ce ty) /\
           ~abi_malformed_site_range
              (abi_malformed_scratch_sites st en func) s u a 1 ==>
           (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
      alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ==>
  expr_body_pre_mods mods cenv cx env (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args dflt)
    es /\
  ret_type <> NoneT /\
  evaluate_type (get_tenv cx) ret_type = SOME actual_tv /\
  cap = abi_size_bound cenv.ce_struct_fields (if needs_external_call_wrap ret_type then TupleT
    [ret_type] else ret_type) /\
  abi_static_size cenv.ce_struct_fields (if needs_external_call_wrap ret_type then TupleT [ret_type]
    else ret_type) <= LENGTH bs /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info cenv.ce_struct_fields cenv (if needs_external_call_wrap ret_type then TupleT
      [ret_type] else ret_type)) hs = ((),de) /\
  fn_has_code hs de func /\ fn_inst_ids_distinct func /\
  valid_horizon cx st0 H0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    abi_malformed_entry H ctx func cenv cx ee hs (abi_malformed_scratch_sites hs de func) dstid live
      (Lit 0w) hi (Var source) (Var output) (w2n ro) (LENGTH (TAKE cap bs)) (TAKE cap bs) 0 dest
        (type_memory_bytes cenv (if needs_external_call_wrap ret_type then TupleT [ret_type] else
        ret_type)) u) /\
  ~u.vs_halted /\ u.vs_current_bb = hs.cs_current_bb /\
  u.vs_inst_idx = LENGTH hs.cs_current_insts /\
  eval_operand (Var source) t = SOME ro /\
  FLOOKUP G source = SOME (prov_base,span) /\ 0 < span /\
  prov_base + span <= u.vs_alloca_next /\
  ~retpc_var func source /\ (?ep. hi = Var ep /\ ~retpc_var func ep) /\
  op_taint tn (Var source) = {} /\
  prov_base <= w2n ro /\ w2n ro + cap <= prov_base + span /\
  alloca_inv t /\ FLOOKUP t.vs_allocas live = SOME (w2n ro,bufsz) /\
  cap <= bufsz /\
  (!i. w2n ro <= i /\ i < w2n ro + MIN cap (LENGTH bs) ==> i NOTIN tn.t_mem) /\
  lookup_var source u = lookup_var source t /\
  FLOOKUP Gf source = FLOOKUP G source /\
  op_taint tm (Var source) = op_taint tn (Var source) /\
  (!i. i < t.vs_alloca_next /\
       (retaint ==> w2n ro <= i /\ i < w2n ro + MIN cap (LENGTH bs)) ==>
    (i IN tm.t_mem <=> i IN tn.t_mem)) /\
  ptr_covers Gf tm output u (type_memory_bytes cenv (if needs_external_call_wrap ret_type then TupleT
    [ret_type] else ret_type)) /\
  abi_decode_end_operand Gf tm (Var source) hi /\
  alloca_history func u /\
  wb_frame cenv es ee sa s0 u /\ local_ptrs_reserved cenv sa /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_id <= dstid /\ dstid < sb.cs_next_id /\
  sa.cs_next_id <= hs.cs_next_id /\ sa.cs_next_var <= hs.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  s0.vs_alloca_next <= u.vs_alloca_next /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     storage_well_formed_on cx ee (FST H) /\
     ghost_inv_at (DF H) lo rb cenv cx ee Gf tm u) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 Gf tm ==>
  case evaluate_abi_decode_return (get_tenv cx) ret_type bs of
    INR err => ?z Gr tr. !D explicit.
      gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (u,Gf,tm) [] (Abort Revert_abort z,Gr,tr)
  | INL value => ?z Gd td.
      (!D explicit. gas_origin_ptr_path retaint (D,lo,explicit,ctx,func,PG)
        (u,Gf,tm) [] (OK z,Gd,td)) /\
      ~z.vs_halted /\ z.vs_current_bb = de.cs_current_bb /\
      z.vs_inst_idx = LENGTH de.cs_current_insts /\ alloca_history func z /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        vv_post H ctx func cenv cx (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args
          dflt) es sa sb s0 ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) z /\
        vv_store_bound cx (expr_type (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts)
          args dflt)) (lowered_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) z /\
        vv_own cenv cx (post_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) sa sb ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory))
          z /\
        ptr_vv_ok cx (post_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) ee Gd td
          z /\
        ptr_buf_ok cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args dflt) (Var
          output) Gd z /\
        ghost_inv_at (DF H) lo rb cenv cx ee Gd td z /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 Gd td /\
        s0.vs_alloca_next <= z.vs_alloca_next /\
        (!i. i < lo ==>
          mem_bytes_at i 1 z.vs_memory = mem_bytes_at i 1 u.vs_memory /\
          (i IN td.t_mem ==> i IN tm.t_mem)))
Proof
  disch_then (mk_asm "valid") >>
  strip_tac >>
  qabbrev_tac `rt = if needs_external_call_wrap ret_type then TupleT [ret_type] else ret_type` >>
  qabbrev_tac `tv = if needs_external_call_wrap ret_type then TupleTV [actual_tv] else actual_tv` >>
  `rt = (if needs_external_call_wrap ret_type then TupleT [ret_type] else ret_type) /\
   tv = (if needs_external_call_wrap ret_type then TupleTV [actual_tv] else actual_tv)`
    by simp[Abbr `rt`,Abbr `tv`] >>
  drule_all extcall_return_layout_mods >>
  qpat_assum `evaluate_type _ _ = SOME actual_tv` (fn aty =>
    qpat_assum `rt = _` (fn wrap => qpat_assum `tv = _` (fn tvwrap =>
      disch_then (strip_assume_tac o SIMP_RULE bool_ss
        [LET_THM,pairTheory.UNCURRY,optionTheory.SOME_11,aty,GSYM wrap,GSYM tvwrap])))) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> abi_malformed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (drule_then assume_tac) >>
  qpat_assum `!H. valid_horizon _ _ H _ ==> storage_well_formed_on _ _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `alloca_inv u` by
    (qhdtm_assum `abi_malformed_entry` (mp_tac o REWRITE_RULE [abi_malformed_entry_def]) >>
     strip_tac >> drule stmt_state_rel_local_ptrs_alloca >> simp[]) >>
  `gas_path_mem ctx func u 0 (OK u)` by simp[gas_path_mem_rules] >>
  qpat_x_assum `cap = abi_size_bound _ _` SUBST_ALL_TAC >>
  drule_at (Pat `abi_malformed_entry`)
    (SIMP_RULE bool_ss []
      (Q.INST [`entry` |-> `u`, `GP` |-> `Gf`, `tp` |-> `tm`]
        extcall_return_buffer_decoder_entry)) >>
  disch_then (drule_at_then (Pat `abi_decoder_coherent`) drule_all) >>
  qpat_assum `rt = _` (fn wrap =>
    qpat_assum `abi_size_bound _ _ = vyper_abi_size_bound _ _` (fn bound =>
      disch_then (strip_assume_tac o PURE_REWRITE_RULE [GSYM wrap,GSYM bound]))) >>
  Cases_on `evaluate_abi_decode_return (get_tenv cx) ret_type bs` >>
  simp_tac bool_ss [sumTheory.sum_case_def]
  >- (rename1 `evaluate_abi_decode_return _ _ _ = INL value` >>
      qpat_x_assum `!v. INL _ = INL v ==> _`
        (qspec_then `value` (assume_tac o REWRITE_RULE [])) >>
      SUBGOAL_THEN (Term `?(b:num) sz. FLOOKUP Gf (source:string) = SOME (b,sz) /\ 0 < sz`) ASSUME_TAC
      >- (qexistsl_tac [`prov_base`,`span`] >> simp[]) >>
      asm_x "valid" (drule_at_then (Pat `abi_valid_allocated_entry`)
        (drule_all o SIMP_RULE bool_ss [n2w_w2n,arithmeticTheory.ADD_CLAUSES,arithmeticTheory.SUB_0])) >>
      disch_then (qspec_then `PG` (qx_choose_then `z` (qx_choose_then `Gd`
        (qx_choose_then `td` (map_every assume_tac o CONJUNCTS))))) >>
      qhdtm_assum `abi_valid_allocated_post`
        (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_valid_allocated_post_def]) >>
      qexistsl_tac [`z`,`Gd`,`td`] >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      qhdtm_x_assum `abi_malformed_entry` kall_tac >>
      qhdtm_x_assum `ghost_inv_at` kall_tac >>
      qhdtm_x_assum `storage_well_formed_on` kall_tac >>
      qx_gen_tac `H` >> disch_tac >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> abi_malformed_entry _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
        (qspec_then `H` (drule_then assume_tac)) >>
      qpat_x_assum `!H. valid_horizon _ _ H _ ==> storage_well_formed_on _ _ _ /\ _`
        (qspec_then `H` (drule_then strip_assume_tac)) >>
      qpat_assum `rt = _` (fn wrap => qpat_assum `tv = _` (fn tvwrap =>
        drule_at (Pat `abi_valid_allocated_post`)
          (SIMP_RULE bool_ss [GSYM wrap,GSYM tvwrap,DE_MORGAN_THM]
            extcall_return_decoded_post))) >>
      disch_then drule_all >> disch_then ACCEPT_TAC) >>
  rename1 `evaluate_abi_decode_return _ _ _ = INR err` >>
  `!bb ep. lookup_block u.vs_current_bb func.fn_blocks = SOME bb ==>
    (((?n. type_to_abi_dec_info cenv.ce_struct_fields cenv rt = DecBytestring n) /\
      32 > LENGTH (TAKE (abi_size_bound cenv.ce_struct_fields rt) bs) ==>
       anchored_before bb.bb_instructions u.vs_inst_idx (u.vs_inst_idx+6) ep) /\
     ((?ei stride msz dyn cap. type_to_abi_dec_info cenv.ce_struct_fields cenv rt =
          DecDynArray ei stride msz dyn cap) /\
      32 > LENGTH (TAKE (abi_size_bound cenv.ce_struct_fields rt) bs) ==>
       anchored_before bb.bb_instructions u.vs_inst_idx (u.vs_inst_idx+7) ep))` by
    (`?fields. rt = TupleT fields` by
       (qpat_assum `rt = _` (fn th => PURE_ONCE_REWRITE_TAC [th]) >>
        MATCH_ACCEPT_TAC extcall_return_decoder_is_tuple) >>
     qpat_assum `rt = TupleT _` SUBST1_TAC >>
     simp_tac (srw_ss()) [cj 5 type_to_abi_dec_info_def]) >>
  qpat_x_assum `!err. INR _ = INR err ==> _`
    (qspec_then `err` (map_every assume_tac o CONJUNCTS o REWRITE_RULE [])) >>
  `prov_base + span < 2 ** 254` by
    (qhdtm_assum `abi_malformed_entry`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [abi_malformed_entry_def]) >>
     disch_then (mp_tac o MATCH_MP stmt_state_rel_alloca_room) >>
     rewrite_tac[exprLoweringPropsTheory.alloca_room_def] >>
     strip_tac >> decide_tac) >>
  Q.SUBGOAL_THEN `?src ep. Var source = Var src /\ hi = Var ep /\
     ~retpc_var func src /\ ~retpc_var func ep /\
     abi_decode_ptr_window Gf tm u src ro (LENGTH (TAKE
       (abi_size_bound cenv.ce_struct_fields rt) bs)) /\
     abi_decode_end_operand Gf tm (Var source) hi /\
     (?site site_sz. FLOOKUP Gf src = SOME (site,site_sz) /\
       0 < site_sz /\ site + site_sz < 2 ** 254) /\
     (!bb. lookup_block u.vs_current_bb func.fn_blocks = SOME bb ==>
       (((?n. type_to_abi_dec_info cenv.ce_struct_fields cenv rt = DecBytestring n) /\
         32 > LENGTH (TAKE (abi_size_bound cenv.ce_struct_fields rt) bs) ==>
          anchored_before bb.bb_instructions u.vs_inst_idx (u.vs_inst_idx+6) ep) /\
        ((?ei stride msz dyn cap. type_to_abi_dec_info cenv.ce_struct_fields cenv rt =
           DecDynArray ei stride msz dyn cap) /\
         32 > LENGTH (TAKE (abi_size_bound cenv.ce_struct_fields rt) bs) ==>
          anchored_before bb.bb_instructions u.vs_inst_idx (u.vs_inst_idx+7) ep)))` (mk_asm "packet")
  >- (qexistsl_tac [`source`,`ep`] >>
     simp_tac bool_ss [] >>
     rpt (conj_tac >- first_assum ACCEPT_TAC) >>
     conj_tac
     >- (qexistsl_tac [`prov_base`,`span`] >> asm_rewrite_tac[]) >>
     gen_tac >>
     qpat_assum `!bb ep. lookup_block _ _ = SOME bb ==> _`
       (qspecl_then [`bb`,`ep`] ACCEPT_TAC)) >>
  qpat_assum `abi_malformed_entry H0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_then Any (drule_at_then (Pat `abi_decoder_coherent`) mp_tac)
     (Q.INST [`pos` |-> `Var source`, `ceiling` |-> `ceiling`,
              `G` |-> `Gf`, `tn` |-> `tm`, `lo` |-> `lo`, `PG` |-> `PG`]
       abiDecodeRejectJointTheory.abi_malformed_allocated_joint_mode)) >>
  simp_tac bool_ss [n2w_w2n,DROP_0,arithmeticTheory.ADD_CLAUSES,
                    arithmeticTheory.SUB_0,DE_MORGAN_THM] >>
  disch_then (qspecl_then [`tm`,`retaint`,`lo`,`ceiling`,`PG`,`Gf`] mp_tac) >>
  asm_x "packet" assume_tac >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (qx_choose_then `z` (qx_choose_then `Gr` (qx_choose_then `tr`
    (map_every assume_tac o CONJUNCTS)))) >>
  qexistsl_tac [`z`,`Gr`,`tr`] >> first_assum ACCEPT_TAC
QED

Theorem extcall_return_sized_decode:
  (!H0 ce env sf ty tv v ctx func cenv cx es st en source hi output
    B L xs p d dstid live ceiling s G tn lo PG.
    abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es
      st en (Lit 0w) hi (Var source) (Var output) B L xs p d dstid live ceiling s /\
    abi_decode_ptr_window G tn s source (n2w (B+p)) (L-p) /\
    ptr_covers G tn output s (type_memory_bytes ce ty) /\
    (?b sz. FLOOKUP G source = SOME (b,sz) /\ 0 < sz) /\
    abi_decode_end_operand G tn (Var source) hi /\
    allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s ==>
    ?u G' tn'.
      abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
        d (type_memory_bytes ce ty) s u /\
      u.vs_accounts = s.vs_accounts /\ u.vs_transient = s.vs_transient /\
      u.vs_call_ctx = s.vs_call_ctx /\ u.vs_immutables = s.vs_immutables /\
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (s,G,tn) [] (OK u,G',tn')) /\
      ptr_covers G' tn' output u (type_memory_bytes ce ty) /\
      abi_decode_ptr_window G' tn' u source (n2w (B+p)) (L-p) /\
      (!mem. mem_agree_outside tn'.t_mem u.vs_memory mem ==>
         val_in_memory tv v d mem) /\
      (!x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
         FLOOKUP G' x = FLOOKUP G x /\
         op_taint tn' (Var x) = op_taint tn (Var x)) /\
      tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\
      tn'.t_imm = tn.t_imm /\
      (!a. ~(d <= a /\ a < d+type_memory_bytes ce ty) /\
           ~abi_malformed_site_range
              (abi_malformed_scratch_sites st en func) s u a 1 ==>
           (a IN tn'.t_mem <=> a IN tn.t_mem)) /\
      alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next) ==>
  expr_body_pre_mods mods cenv cx env (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args dflt)
    es /\
  ret_type <> NoneT /\
  evaluate_type (get_tenv cx) ret_type = SOME actual_tv /\
  cap = abi_size_bound cenv.ce_struct_fields (if needs_external_call_wrap ret_type then TupleT
    [ret_type] else ret_type) /\
  abi_static_size cenv.ce_struct_fields (if needs_external_call_wrap ret_type then TupleT [ret_type]
    else ret_type) <= LENGTH bs /\
  compile_abi_decode_to_buf (Var output) (Var source) MLOAD (Lit 0w) hi
    (type_to_abi_dec_info cenv.ce_struct_fields cenv (if needs_external_call_wrap ret_type then TupleT
      [ret_type] else ret_type)) hs = ((),de) /\
  fn_has_code hs de func /\ fn_inst_ids_distinct func /\
  valid_horizon cx st0 H0 ee.storage_trace /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
    abi_malformed_entry H ctx func cenv cx ee hs (abi_malformed_scratch_sites hs de func) dstid live
      (Lit 0w) hi (Var source) (Var output) (w2n ro) (LENGTH (TAKE cap bs)) (TAKE cap bs) 0 dest
        (type_memory_bytes cenv (if needs_external_call_wrap ret_type then TupleT [ret_type] else
        ret_type)) u) /\
  ~u.vs_halted /\ u.vs_current_bb = hs.cs_current_bb /\
  u.vs_inst_idx = LENGTH hs.cs_current_insts /\
  eval_operand (Var source) t = SOME ro /\
  FLOOKUP G source = SOME (prov_base,span) /\ 0 < span /\
  prov_base + span <= u.vs_alloca_next /\
  ~retpc_var func source /\ (?ep. hi = Var ep /\ ~retpc_var func ep) /\
  op_taint tn (Var source) = {} /\
  prov_base <= w2n ro /\ w2n ro + cap <= prov_base + span /\
  alloca_inv t /\ FLOOKUP t.vs_allocas live = SOME (w2n ro,bufsz) /\
  cap <= bufsz /\
  (!i. w2n ro <= i /\ i < w2n ro + MIN cap (LENGTH bs) ==> i NOTIN tn.t_mem) /\
  lookup_var source u = lookup_var source t /\
  FLOOKUP Gf source = FLOOKUP G source /\
  op_taint tm (Var source) = op_taint tn (Var source) /\
  (!i. i < t.vs_alloca_next ==> (i IN tm.t_mem <=> i IN tn.t_mem)) /\
  ptr_covers Gf tm output u (type_memory_bytes cenv (if needs_external_call_wrap ret_type then TupleT
    [ret_type] else ret_type)) /\
  abi_decode_end_operand Gf tm (Var source) hi /\
  alloca_history func u /\
  wb_frame cenv es ee sa s0 u /\ local_ptrs_reserved cenv sa /\
  MAP FDOM es.scopes = MAP FDOM ee.scopes /\
  sa.cs_next_id <= dstid /\ dstid < sb.cs_next_id /\
  sa.cs_next_id <= hs.cs_next_id /\ sa.cs_next_var <= hs.cs_next_var /\
  (!x sz. cenv.ce_return_buf = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  (!x sz. cenv.ce_return_pc = SOME (PtrVar (Var x) sz) ==> not_fresh_at sa x) /\
  s0.vs_alloca_next <= u.vs_alloca_next /\
  (!H. valid_horizon cx st0 H ee.storage_trace ==>
     storage_well_formed_on cx ee (FST H) /\
     ghost_inv_at (DF H) lo rb cenv cx ee Gf tm u) /\
  ghost_kept_at lo cenv es sa G0 tn0 s0 Gf tm ==>
  case evaluate_abi_decode_return (get_tenv cx) ret_type bs of
    INR err => ?z Gr tr. !D explicit.
      gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (u,Gf,tm) [] (Abort Revert_abort z,Gr,tr)
  | INL value => ?z Gd td.
      (!D explicit. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
        (u,Gf,tm) [] (OK z,Gd,td)) /\
      ~z.vs_halted /\ z.vs_current_bb = de.cs_current_bb /\
      z.vs_inst_idx = LENGTH de.cs_current_insts /\ alloca_history func z /\
      (!H. valid_horizon cx st0 H ee.storage_trace ==>
        vv_post H ctx func cenv cx (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args
          dflt) es sa sb s0 ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) z /\
        vv_store_bound cx (expr_type (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts)
          args dflt)) (lowered_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) z /\
        vv_own cenv cx (post_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) sa sb ee (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory))
          z /\
        ptr_vv_ok cx (post_value_type cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type)
          opts) args dflt)) (Value value) (LocatedValue ann (mk_ptr (Var output) LocMemory)) ee Gd td
          z /\
        ptr_buf_ok cenv (Call ann (ExtCall stat skip (fname,arg_types,ret_type) opts) args dflt) (Var
          output) Gd z /\
        ghost_inv_at (DF H) lo rb cenv cx ee Gd td z /\
        ghost_kept_at lo cenv es sa G0 tn0 s0 Gd td /\
        s0.vs_alloca_next <= z.vs_alloca_next /\
        (!i. i < lo ==>
          mem_bytes_at i 1 z.vs_memory = mem_bytes_at i 1 u.vs_memory /\
          (i IN td.t_mem ==> i IN tm.t_mem)))
Proof
  simp_tac bool_ss [] >> ACCEPT_TAC (SIMP_RULE bool_ss [] (Q.INST [`retaint` |-> `F`] extcall_return_sized_decode_mode))
QED
