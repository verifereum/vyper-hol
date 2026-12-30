(* Connect the head guard and member navigation to the mixed-prefix decoder. *)
Theory abiDecodeRejectMemberTable
Ancestors
  abiDecodeRejectComplexHead abiDecodeRejectMemberPrefix
  abiDecodeValidJoint abiDecodeValidMemberTraversal abiMalformedParentAggregate
  abiMalformedAggregateFirstBadChild abiDecoderComplexExecute abiMalformedBoundedContract
  abiMalformedRecursiveInterface abiMalformedMemberSetup abiDecoderReentry
  abiMalformedEntryProps[qualified,ignore_grammar]
  stateRelProj venomMemDefs loweringStateRelDefs bodyPtrBopScalarSeq
  bodyPtrSignedConvertSourceFrame abiDecodePtrMemberFrame decoderGhostFramePtr
  bodyFullPathHistory exprSimAbiDecodeCompositePrefix exprLoweringProps
  ptrDiscipline compileEnv fragExec fragGasOriginPtr venomState
  abiDecoderComplexGuard abiDecoderComplexHead abiEncoder abiDecoderMemberInfos abiDecoderMembers
  abiValidAllocatedContract abiDecoderCoherence abiVyperAdmissible vyperABIValid
  vyperABI contractABI valueEncodingTyping vyperTypeSystem vyperValue
  emitHelper emitHelperProps valueEncodingProps abiMalformedBoundedParents
  bodyPtrSubscriptMemoryRebuild abiCallerAbiShape
  finite_map pred_set list rich_list arithmetic words
  bodyFullHashKeccakFixed decodeAbortDefs

val worlds = ``\s t. t.vs_accounts = s.vs_accounts /\ t.vs_transient = s.vs_transient /\
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_immutables = s.vs_immutables``;
val path = ``\s G tn out H z. !D explicit.
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) [] (out,H,z)``;
val abort = ``\s G tn. ?u H z. (^worlds) s u /\ (^path) s G tn (Abort Revert_abort u) H z``;
val pc = ``\st s. fresh_vars_wrt ceiling s /\ ~s.vs_halted /\
  s.vs_current_bb = st.cs_current_bb /\ s.vs_inst_idx = LENGTH st.cs_current_insts``;
val guarded_ghosts = ``\p q x k s G tn extra.
  (?src ep. p = Var src /\ hi = Var ep /\
    ~retpc_var func src /\ ~retpc_var func ep /\
    abi_decode_ptr_window G tn s src (n2w (B+q)) (L-q) /\
    abi_decode_end_operand G tn p hi /\
    (?b sz. FLOOKUP G src = SOME (b,sz) /\ 0 < sz /\ b+sz < 2 ** 254) /\ extra ep) /\
  ptr_covers G tn x s k /\
  allocas_from lo s /\ lo <= s.vs_alloca_next /\ alloca_history func s``;
val ghosts = rhs (concl (SIMP_CONV bool_ss []
  ``\p q x k s G tn. (^guarded_ghosts) p q x k s G tn (\_. T)``));
val short_anchor = ``\di q s ep.
  !bb. lookup_block s.vs_current_bb func.fn_blocks = SOME bb ==>
    (((?n. di = DecBytestring n) /\ q+32 > L ==>
       anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+6) ep) /\
     ((?ei stride msz dyn cap. di = DecDynArray ei stride msz dyn cap) /\ q+32 > L ==>
       anchored_before bb.bb_instructions s.vs_inst_idx (s.vs_inst_idx+7) ep))``;
val entry = ``\st en p x q a k s.
  abi_malformed_entry H0 ctx func cenv cx es st
    (abi_malformed_scratch_sites st en func) dstid live
    (Lit 0w) hi p (Var x) B L xs q a k s``;
val old_live = ``\st (G:string |-> num # num) tn H z. !x. abi_decoder_operand_live st.cs_next_var (Var x) ==>
  FLOOKUP H x = FLOOKUP G x /\ op_taint z (Var x) = op_taint tn (Var x)``;
val source_pos = ``\ty ao. b + (if dec_info_needs_offset (type_to_abi_dec_info (sf:string |-> (string # type # num) list) ce ty)
  then abi_head_word (DROP (b+ao) (xs:word8 list)) else ao)``;
val source_view = ``\ty q. if is_dynamic (vyper_to_abi_type env ty) then DROP q (xs:word8 list)
  else TAKE (static_length (vyper_to_abi_type env ty)) (DROP q xs)``;
val malformed_view = ``\ty bytes. ~(vyper_decode_valid_enc (vyper_to_abi_type env ty) bytes /\
  abi_vyper_admissible env ty (dec (vyper_to_abi_type env ty) bytes))``;
val child_contract = ``\ty. !st en p x q a s G tn.
  compile_abi_decode_to_buf (Var x) p MLOAD (Lit 0w) hi
    (type_to_abi_dec_info (sf:string |-> (string # type # num) list) ce ty) st = ((),en) /\ fn_has_code st en func /\
  (^entry) st en p x q a (type_memory_bytes ce ty) s /\
  (case type_to_abi_dec_info (sf:string |-> (string # type # num) list) ce ty of DecPrimWord clamp => q+32 <= L | _ => T) /\
  (^pc) st s /\ en.cs_next_var <= ceiling.cs_next_var /\
  (^malformed_view) ty ((^source_view) ty q) /\
  (^guarded_ghosts) p q x (type_memory_bytes ce ty) s G tn
    ((^short_anchor) (type_to_abi_dec_info sf ce ty) q s) ==> (^abort) s G tn``;

(* The ordinary child success specification, at the fixed external parameters. *)
val valid_child = ``!ty tv v st en p x q a s G tn.
  abi_valid_allocated_entry H0 ce env sf ty tv v ctx func cenv cx es st en
    (Lit 0w) hi p (Var x) B L xs q a dstid live ceiling s /\
  (^ghosts) p q x (type_memory_bytes ce ty) s G tn ==>
  ?u H z. abi_valid_allocated_post tv v ctx func cenv cx es st en ceiling dstid
      a (type_memory_bytes ce ty) s u /\ (^worlds) s u /\ (^path) s G tn (OK u) H z /\
    ptr_covers H z x u (type_memory_bytes ce ty) /\
    (!mem. mem_agree_outside z.t_mem u.vs_memory mem ==> val_in_memory tv v a mem) /\
    (^old_live) st G tn H z /\
    z.t_stor = tn.t_stor /\ z.t_trans = tn.t_trans /\ z.t_imm = tn.t_imm /\
    (!k. ~(a <= k /\ k < a+type_memory_bytes ce ty) /\
      ~abi_malformed_site_range (abi_malformed_scratch_sites st en func) s u k 1 ==>
      (k IN z.t_mem <=> k IN tn.t_mem)) /\
    alloca_history func u /\ allocas_from lo u /\ lo <= u.vs_alloca_next``;

val head_sum = ``\ts. SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) ts))``;
val dest_sum = ``\ts. SUM (MAP (type_memory_bytes ce) ts)``;
val good_view = ``\ty ao.
  (^source_pos) ty ao <= L /\
  (is_dynamic (vyper_to_abi_type env ty) \/
   (^source_pos) ty ao + static_length (vyper_to_abi_type env ty) <= L) /\
  vyper_decode_valid_enc (vyper_to_abi_type env ty) (DROP ((^source_pos) ty ao) xs) /\
  (?v. abi_to_vyper env ty
         (dec (vyper_to_abi_type env ty) (DROP ((^source_pos) ty ao) xs)) = SOME v)``;
val prefix_members = ``\ts i. !j. j <= i ==>
  (?tv. abi_decoder_coherent ce env sf (EL j ts) tv /\
        assignable_type env (EL j ts) /\
        (?av. has_type (vyper_to_abi_type env (EL j ts)) av) /\
        abi_decode_bytes_widths env (EL j ts) /\
        type_memory_size tv < dimword (:256) /\ abi_size_bound sf (EL j ts) < dimword (:256) /\
        (^child_contract) (EL j ts)) /\
  (^dest_sum) (TAKE j ts) + type_memory_bytes ce (EL j ts) <= outsz /\
  (if j = i then
     (^malformed_view) (EL j ts)
       ((^source_view) (EL j ts) ((^source_pos) (EL j ts) ((^head_sum) (TAKE j ts))))
   else (^good_view) (EL j ts) ((^head_sum) (TAKE j ts)))``;

fun at_retaint tm = Term.subst
  [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] tm;

Theorem malformed_table_valid_child_mode[local]:
  (^(at_retaint valid_child))
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `p = Var src` SUBST_ALL_TAC >>
  mp_tac (Q.INST [`source` |-> `src`,`output` |-> `x`,`p` |-> `q`,`d` |-> `a`]
    abi_valid_allocated_joint_mode) >>
  (impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`b`,`sz`] >> asm_rewrite_tac[])) >>
  disch_then (qx_choosel_then [`u`,`H`,`z`] strip_assume_tac) >>
  qexistsl_tac [`u`,`H`,`z`] >> asm_rewrite_tac[]
QED

Theorem malformed_table_valid_child[local]:
  (^valid_child)
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_valid_child_mode)
QED

Theorem malformed_table_head_then_prefix_mode[local]:
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] valid_child)) /\ fn_inst_ids_distinct func /\
  (^entry) st en pos output b d outsz s /\ (^pc) st s /\ (^ghosts) pos b output outsz s G tn /\
  en.cs_next_var <= ceiling.cs_next_var /\ fn_has_code st en func /\
  compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce ts)) st = ((),en) /\
  FOLDR (\(_,asz,_) acc. asz + acc) 0 (abi_decoder_member_infos sf ce ts) = (^head_sum) ts /\
  (^head_sum) ts < 2 ** 254 /\
  (L < b + (^head_sum) ts \/
   ?i. i < LENGTH ts /\ (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] prefix_members)) ts i) ==>
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] abort)) s G tn
Proof
  BETA_TAC >> disch_then (fn th => let val cs = CONJUNCTS th in
    MAP_EVERY assume_tac (List.take (cs, length cs - 1)) >>
    mk_asm "scan" (List.last cs) end) >>
  qpat_x_assum `?src ep. pos = Var src /\ _`
    (qx_choosel_then [`src`,`ep`] (MAP_EVERY STRIP_ASSUME_TAC o CONJUNCTS)) >>
  qpat_x_assum `pos = Var src` SUBST_ALL_TAC >>
  qabbrev_tac `headsz = SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) ts))` >>
  drule abi_decoder_complex_trace >> simp_tac bool_ss [] >>
  disch_then (qx_choose_then `sh` strip_assume_tac) >>
  qpat_assum `FOLDR _ _ _ = headsz` (fn th =>
    qpat_x_assum `abi_decode_complex_end_guard _ _ _ _ = _`
      (assume_tac o PURE_REWRITE_RULE [th])) >>
  drule_all (SRULE [abiDecoderContractTheory.abi_decode_source_opcode_def]
    (Q.INST [`opc` |-> `MLOAD`] abi_decoder_complex_code)) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `sh.cs_next_var <= ceiling.cs_next_var` by decide_tac >>
  Cases_on `b+headsz <= L`
  >- (drule_all decoder_joint_complex_guard_mode >>
      disch_then (qspecl_then [`retaint`,`PG`] (qx_choosel_then [`r`,`H`,`z`] strip_assume_tac)) >>
      `abi_malformed_scratch_sites sh en func SUBSET abi_malformed_scratch_sites st en func` by
        (irule abi_malformed_scratch_sites_nested >> simp[]) >>
      `local_ptrs_reserved cenv sh` by
        (irule local_ptrs_reserved_next_var >> qexists_tac `st` >> fs[abi_malformed_entry_def]) >>
      `(^entry) sh en (Var src) output b d outsz r` by
        (BETA_TAC >> drule_all abi_malformed_aggregate_reentry >> simp[]) >>
      `b + (^head_sum) ts <= L` by
        (BETA_TAC >>
         qpat_assum `Abbrev (headsz = _)`
           (pure_once_rewrite_tac o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
         first_assum ACCEPT_TAC) >>
      `(?i. i < LENGTH ts /\ (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] prefix_members)) ts i)` by
        (BETA_TAC >> asm "scan" mp_tac >> simp[GSYM arithmeticTheory.NOT_LESS]) >>
      rename1 `i < LENGTH ts` >>
      `(^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] abort)) r H z` suffices_by
        (BETA_TAC >> disch_then (qx_choosel_then [`u`,`Hf`,`zf`] strip_assume_tac) >>
         qexistsl_tac [`u`,`Hf`,`zf`] >> conj_tac >- asm_rewrite_tac[] >>
         rpt gen_tac >>
         qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (r,H,z) [] _`
           (qspecl_then [`D`,`explicit`] mp_tac) >>
         qpat_assum `!D explicit. gas_origin_ptr_path retaint _ (s,G,tn) [] (OK r,H,z)`
           (qspecl_then [`D`,`explicit`] mp_tac) >>
         POP_ASSUM_LIST (K all_tac) >>
         metis_tac[gas_origin_ptr_path_append, APPEND_NIL]) >>
      BETA_TAC >>
      mp_tac (Q.INST [`pos` |-> `Var src`] (BETA_RULE malformed_table_prefix_reject_joint_mode)) >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then (qspecl_then [`i`,`ts`,`0`,`0`,`sh`,`en`,`r`,`H`,`z`] mp_tac) >>
      simp_tac bool_ss [ADD_CLAUSES, LET_THM] >>
      rule_assum_tac BETA_RULE >>
      qpat_assum `!j. j <= i ==> _` (assume_tac o SIMP_RULE bool_ss [ADD_CLAUSES, LET_THM]) >>
      (impl_tac >-
        (asm_simp_tac bool_ss [] >>
         qexistsl_tac [`src`,`ep`] >> asm_rewrite_tac[] >>
         qexistsl_tac [`b'`,`sz`] >> asm_rewrite_tac[])) >>
      disch_then ACCEPT_TAC) >>
  `ctx_has_dalloca ctx ==> allocas_below_fmp s` by
    (qhdtm_assum `abi_malformed_entry`
       (ACCEPT_TAC o MATCH_MP abiMalformedEntryPropsTheory.abi_malformed_entry_allocas_below_fmp)) >>
  qhdtm_assum `abi_malformed_entry`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [abi_malformed_entry_def, EVERY_DEF]) >>
  qpat_x_assum `hi = Var ep` SUBST_ALL_TAC >>
  `B+b <= B+L /\ B+L < dimword (:256) /\
   lookup_var src s = SOME (n2w (B+b)) /\ lookup_var ep s = SOME (n2w (B+L))` by
    fs[abi_malformed_allocated_window_def, eval_operand_def] >>
  `FLOOKUP G ep = FLOOKUP G src /\ op_taint tn (Var ep) = {}` by
    fs[abi_decode_end_operand_def, op_prov_def] >>
  rename1 `FLOOKUP G src = SOME (ib,isz)` >>
  `ib <= B+b /\ B+L <= ib+isz /\ op_taint tn (Var src) = {}` by
    (MAP_EVERY (fn pat => qpat_assum pat mp_tac)
       [`abi_decode_ptr_window G tn s src _ _`,`FLOOKUP G src = SOME (ib,isz)`,
        `B+b <= B+L`,`B+L < dimword (:256)`] >>
     POP_ASSUM_LIST (K all_tac) >>
     rw[abi_decode_ptr_window_def, bodyPtrDefsTheory.ptr_covers_def] >>
     `w = n2w (B+b)` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `w = n2w (B+b)` SUBST_ALL_TAC >>
     `B+b < dimword (:256)` by decide_tac >>
     fs[w2n_n2w, LESS_MOD] >> decide_tac) >>
  `B+b = ib+(B+b-ib) /\ B+L = ib+(B+L-ib)` by decide_tac >>
  mp_tac (Q.INST [`p` |-> `B+b-ib`,`h` |-> `B+L-ib`,
      `b` |-> `ib`,`cap` |-> `isz`,`sa` |-> `st`,`sb` |-> `sh`,
      `hi` |-> `ep`,`k` |-> `headsz`,`s` |-> `s`,`lo` |-> `lo`,`PG` |-> `PG`]
    malformed_complex_end_guard_abort_mode) >>
  impl_tac >-
    (asm_simp_tac bool_ss [EVERY_DEF] >> rpt conj_tac >>
     FIRST [first_assum ACCEPT_TAC, decide_tac, metis_tac[]]) >>
  simp_tac bool_ss [CONJ_ASSOC]
QED

Theorem malformed_table_head_then_prefix[local]:
  (^valid_child) /\ fn_inst_ids_distinct func /\
  (^entry) st en pos output b d outsz s /\ (^pc) st s /\ (^ghosts) pos b output outsz s G tn /\
  en.cs_next_var <= ceiling.cs_next_var /\ fn_has_code st en func /\
  compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce ts)) st = ((),en) /\
  FOLDR (\(_,asz,_) acc. asz + acc) 0 (abi_decoder_member_infos sf ce ts) = (^head_sum) ts /\
  (^head_sum) ts < 2 ** 254 /\
  (L < b + (^head_sum) ts \/
   ?i. i < LENGTH ts /\ (^prefix_members) ts i) ==>
  (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_head_then_prefix_mode)
QED

(* Keep the source scan's ABI slice separate from the compiler's member cursor. *)
val abi_view = ``\a q. if is_dynamic a then DROP q (xs:word8 list)
                         else TAKE (static_length a) (DROP q xs)``;
val abi_ok = ``\e t z. vyper_decode_valid_enc (vyper_to_abi_type e t) z /\
                       abi_vyper_admissible e t (dec (vyper_to_abi_type e t) z)``;
val member_position = ``\ce (f:string |-> (string # type # num) list) b ao t. b +
  (if dec_info_needs_offset (type_to_abi_dec_info f ce t)
   then abi_head_word (DROP (b+ao) xs) else ao)``;
val head_prefix = ``\e ts j. SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type e) (TAKE j ts)))``;
val member_meta = ``\ce e f par ts j.
  abi_decode_bytes_widths e (EL j ts) /\
  (?u. abi_decoder_coherent ce e f (EL j ts) u /\
       type_memory_size u = type_memory_bytes ce (EL j ts)) /\
  abi_size_bound f (EL j ts) < dimword (:256) /\
  SUM (MAP (type_memory_bytes ce) (TAKE j ts)) + type_memory_bytes ce (EL j ts) <=
    type_memory_bytes ce par``;
val member_good = ``\ce e f b ao t.
  (b + ao + abi_member_head_size (vyper_to_abi_type e t) <= LENGTH xs /\
   (^abi_ok) e t
     (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs))) /\
  (^member_position) ce f b ao t <= LENGTH xs /\
  (is_dynamic (vyper_to_abi_type e t) \/
   (^member_position) ce f b ao t + static_length (vyper_to_abi_type e t) <= LENGTH xs) /\
  vyper_decode_valid_enc (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs) /\
  dec (vyper_to_abi_type e t)
    (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs)) =
  dec (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs) /\
  (?v. abi_to_vyper e t
         (dec (vyper_to_abi_type e t) (DROP ((^member_position) ce f b ao t) xs)) = SOME v)``;
val member_bad = ``\ce e f b ao t.
  LENGTH xs < b + ao + abi_member_head_size (vyper_to_abi_type e t) \/
  (b + ao + abi_member_head_size (vyper_to_abi_type e t) <= LENGTH xs /\
   ~(^abi_ok) e t
     (abi_decode_member_bytes (vyper_to_abi_type e t) (DROP b xs) (DROP (b+ao) xs)) /\
   ~(^abi_ok) e t ((^abi_view) (vyper_to_abi_type e t) ((^member_position) ce f b ao t)) /\
   (dimword (:256) <= (^member_position) ce f b ao t \/
    (LENGTH xs < (^member_position) ce f b ao t /\
     (^member_position) ce f b ao t < dimword (:256)) \/
    (^member_position) ce f b ao t <= LENGTH xs))``;
val source_table = ``\ce e f par b ts.
  0 < LENGTH ts /\ LENGTH ts < dimword (:256) /\
  (LENGTH xs < b + (^head_prefix) e ts (LENGTH ts) \/
   (b + (^head_prefix) e ts (LENGTH ts) <= LENGTH xs /\
    (LENGTH ts < dimword (:256) /\ ?i. i < LENGTH ts /\
     (!j. j < i ==> (^member_meta) ce e f par ts j /\
       (^member_good) ce e f b ((^head_prefix) e ts j) (EL j ts)) /\
     (^member_meta) ce e f par ts i /\
     (^member_bad) ce e f b ((^head_prefix) e ts i) (EL i ts))))``;

val member_reject = ``\ts. !ty tv. MEM ty ts /\
  abi_decoder_coherent ce env sf ty tv /\ abi_decode_bytes_widths env ty /\
  assignable_type env ty /\ (?av. has_type (vyper_to_abi_type env ty) av) /\
  type_memory_size tv < dimword (:256) /\ abi_size_bound sf ty < dimword (:256) ==>
  (^child_contract) ty``;

Theorem malformed_table_scan_for_prefix_mode[local]:
  (^source_table) ce env sf par b ts /\ L = LENGTH xs /\
  type_memory_bytes ce par <= outsz /\ outsz < dimword (:256) /\
  EVERY (assignable_type env) ts /\ has_types (vyper_to_abi_types env ts) avs /\
  (^(at_retaint member_reject)) ts ==>
  L < b + (^head_sum) ts \/ ?i. i < LENGTH ts /\ (^(at_retaint prefix_members)) ts i
Proof
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt, vyper_to_abi_types_MAP,
                   has_types_LIST_REL, LIST_REL_EL_EQN, LENGTH_MAP] >>
  disch_then (CONJUNCTS_THEN2 (mk_asm "table")
    (fn th => let val cs = CONJUNCTS th in
      MAP_EVERY assume_tac (List.take (cs, length cs - 1)) >>
      mk_asm "member_reject" (List.last cs) end)) >>
  qpat_x_assum `L = LENGTH xs` SUBST_ALL_TAC >>
  asm "table" (fn th =>
    DISJ_CASES_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 assume_tac
        (qx_choose_then `i` (CONJUNCTS_THEN2 assume_tac
          (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2
            (MAP_EVERY assume_tac o CONJUNCTS) (mk_asm "bad"))))))) (cj 3 th))
  >- asm_rewrite_tac[] >>
  asm_x "table" kall_tac >>
  disj2_tac >> qexists_tac `i` >>
  conj_tac >- simp[] >>
  qx_gen_tac `j` >> disch_tac >>
  `j < LENGTH ts` by decide_tac >>
  `MEM (EL j ts) ts` by simp[EL_MEM] >>
  `assignable_type env (EL j ts) /\ ?av. has_type (vyper_to_abi_type env (EL j ts)) av` by
    (conj_tac >- metis_tac[EVERY_MEM] >>
     qexists_tac `EL j avs` >> fs[EL_MAP]) >>
  Cases_on `j = i`
  >- (qpat_x_assum `j = i` SUBST_ALL_TAC >> simp_tac bool_ss [] >>
      `SUM (MAP abi_member_head_size (MAP (vyper_to_abi_type env) (TAKE i ts))) +
       abi_member_head_size (vyper_to_abi_type env (EL i ts)) <= (^head_sum) ts` by
        (qspecl_then [`ts:type list`,`abi_member_head_size o vyper_to_abi_type env`,
                      `i`,`LENGTH ts`] mp_tac sum_take_element_before >>
         simp[MAP_MAP_o, combinTheory.o_THM]) >>
      qpat_x_assum `?u. abi_decoder_coherent _ _ _ _ u /\ _`
        (qx_choose_then `child_tv` strip_assume_tac) >>
      `type_memory_size child_tv < dimword (:256)` by (simp[] >> decide_tac) >>
      conj_tac >- (qexists_tac `child_tv` >> rpt conj_tac >>
                   FIRST [first_assum ACCEPT_TAC,
                          qexists_tac `av` >> first_assum ACCEPT_TAC,
                          rename1 `abi_decoder_coherent ce env sf (EL k ts) child_tv` >>
                          asm "member_reject" (qspecl_then [`EL k ts`,`child_tv`] mp_tac) >>
                          (impl_tac >- (simp[] >> qexists_tac `av` >> first_assum ACCEPT_TAC)) >>
                          disch_then ACCEPT_TAC]) >>
      conj_tac >- (irule LESS_EQ_TRANS >> qexists_tac `type_memory_bytes ce par` >> simp[]) >>
      asm "bad" mp_tac >> disch_then (DISJ_CASES_THEN2 assume_tac (assume_tac o cj 3))
      >- (`F` suffices_by simp[] >> pop_assum mp_tac >>
          qpat_assum `b + SUM _ <= LENGTH xs` mp_tac >>
          qpat_assum `SUM _ + abi_member_head_size _ <= _` (mp_tac o BETA_RULE) >>
          rpt (pop_assum kall_tac) >> numLib.ARITH_TAC) >> first_assum ACCEPT_TAC) >>
  `j < i` by decide_tac >>
  qpat_assum `!k. k < i ==> _` (qspec_then `j`
    (drule_then (CONJUNCTS_THEN2 (MAP_EVERY STRIP_ASSUME_TAC o CONJUNCTS)
      (MAP_EVERY assume_tac o CONJUNCTS)))) >>
  rename1 `abi_decoder_coherent ce env sf (EL j ts) child_tv` >>
  `type_memory_size child_tv < dimword (:256)` by (simp[] >> decide_tac) >>
  conj_tac >- (qexists_tac `child_tv` >> rpt conj_tac >>
                   FIRST [first_assum ACCEPT_TAC,
                          qexists_tac `av` >> first_assum ACCEPT_TAC,
                          rename1 `abi_decoder_coherent ce env sf (EL k ts) child_tv` >>
                          asm "member_reject" (qspecl_then [`EL k ts`,`child_tv`] mp_tac) >>
                          (impl_tac >- (simp[] >> qexists_tac `av` >> first_assum ACCEPT_TAC)) >>
                          disch_then ACCEPT_TAC]) >>
  conj_tac >- (irule LESS_EQ_TRANS >> qexists_tac `type_memory_bytes ce par` >> simp[]) >>
  asm_simp_tac bool_ss []
QED

Theorem malformed_table_scan_for_prefix[local]:
  (^source_table) ce env sf par b ts /\ L = LENGTH xs /\
  type_memory_bytes ce par <= outsz /\ outsz < dimword (:256) /\
  EVERY (assignable_type env) ts /\ has_types (vyper_to_abi_types env ts) avs /\
  (^member_reject) ts ==>
  L < b + (^head_sum) ts \/ ?i. i < LENGTH ts /\ (^prefix_members) ts i
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_table_scan_for_prefix_mode))
QED

(* Apply the checked scan and execution cuts to the same member layout. *)
Theorem malformed_table_scanned_abort_mode[local]:
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] valid_child)) /\
  fn_inst_ids_distinct func /\
  (^entry) st en pos output b d outsz s /\ (^pc) st s /\ (^ghosts) pos b output outsz s G tn /\
  en.cs_next_var <= ceiling.cs_next_var /\ fn_has_code st en func /\
  compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce ts)) st = ((),en) /\
  LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\ (^dest_sum) ts <= outsz /\
  (^source_table) ce env sf par b ts /\ L = LENGTH xs /\
  type_memory_bytes ce par <= outsz /\ outsz < dimword (:256) /\
  EVERY (assignable_type env) ts /\ has_types (vyper_to_abi_types env ts) avs /\
  (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] member_reject)) ts ==> (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] abort)) s G tn
Proof
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule abi_decoder_member_infos_layout >> strip_tac >>
  drule_all abi_malformed_member_head_capacity >> strip_tac >>
  `outsz < 2 ** 254` by
    (qhdtm_assum `abi_malformed_entry`
       (map_every assume_tac o CONJUNCTS o PURE_REWRITE_RULE [abi_malformed_entry_def]) >>
     qhdtm_assum `abi_malformed_destination`
       (strip_assume_tac o PURE_REWRITE_RULE [abi_malformed_destination_def]) >>
     drule_all abiMalformedEntryPropsTheory.abi_decode_source_alloca_bound >>
     decide_tac) >>
  `(^head_sum) ts < 2 ** 254` by (BETA_TAC >> decide_tac) >>
  `L < b + (^head_sum) ts \/ ?i. i < LENGTH ts /\ (^(Term.subst [``gas_origin_ptr_path F`` |-> ``gas_origin_ptr_path (retaint:bool)``] prefix_members)) ts i` suffices_by
    (simp_tac bool_ss [] >> disch_tac >>
     rule_assum_tac BETA_RULE >>
     MATCH_MP_TAC (SIMP_RULE bool_ss [] malformed_table_head_then_prefix_mode) >>
     asm_rewrite_tac[]) >>
  mp_tac malformed_table_scan_for_prefix_mode >>
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt] >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  asm_simp_tac bool_ss []
QED

Theorem malformed_table_scanned_abort[local]:
  (^valid_child) /\
  fn_inst_ids_distinct func /\
  (^entry) st en pos output b d outsz s /\ (^pc) st s /\ (^ghosts) pos b output outsz s G tn /\
  en.cs_next_var <= ceiling.cs_next_var /\ fn_has_code st en func /\
  compile_abi_decode_to_buf (Var output) pos MLOAD (Lit 0w) hi
    (DecComplex dyn (abi_decoder_member_infos sf ce ts)) st = ((),en) /\
  LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\ (^dest_sum) ts <= outsz /\
  (^source_table) ce env sf par b ts /\ L = LENGTH xs /\
  type_memory_bytes ce par <= outsz /\ outsz < dimword (:256) /\
  EVERY (assignable_type env) ts /\ has_types (vyper_to_abi_types env ts) avs /\
  (^member_reject) ts ==> (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_scanned_abort_mode)
QED

(* Common physical and semantic inputs of the three table constructors. *)
val parent_inputs = ``\par tv.
  abi_decoder_coherent ce env sf par tv /\ abi_decode_bytes_widths env par /\
  compile_abi_decode_to_buf (Var output) b_op MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce par) st = ((),en) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  (?av. has_type (vyper_to_abi_type env par) av) /\ assignable_type env par /\
  type_memory_size tv < dimword (:256) /\ abi_size_bound sf par < dimword (:256) /\
  (^entry) st en b_op output b d (type_memory_bytes ce par) s /\
  (^pc) st s /\ en.cs_next_var <= ceiling.cs_next_var /\
  (^malformed_view) par ((^source_view) par b) /\
  (^ghosts) b_op b output (type_memory_bytes ce par) s G tn``;

Theorem malformed_tuple_table_joint_mode[local]:
  (^(at_retaint valid_child)) /\ (^(at_retaint member_reject)) ts /\
  (^parent_inputs) (TupleT ts) tv ==> (^(at_retaint abort)) s G tn
Proof
  simp_tac bool_ss [LET_THM] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `L = LENGTH xs /\ b < dimword (:256) /\ LENGTH xs < dimword (:256) /\
   type_memory_bytes ce (TupleT ts) < dimword (:256)` by
    (qhdtm_assum `abi_malformed_entry`
      (strip_assume_tac o REWRITE_RULE [abi_malformed_entry_def, abi_malformed_allocated_window_def]) >>
     `L = LENGTH xs` by
       (qpat_assum `mem_bytes_at _ _ _ = xs` (mp_tac o AP_TERM ``LENGTH:word8 list -> num``) >>
        simp[LENGTH_mem_bytes_at]) >>
     rpt conj_tac >> (simp[])) >>
  `(^source_table) ce env sf (TupleT ts) b ts` by
    (qspecl_then [`ce`,`env`,`sf`,`TupleT ts`,`tv`,`xs`,`b`] mp_tac
       malformed_aggregate_first_bad_child >>
     simp_tac bool_ss [LET_THM, vyperASTTheory.type_case_def, ADD_CLAUSES] >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     simp_tac bool_ss []) >>
  qpat_assum `abi_decoder_coherent _ _ _ (TupleT _) _`
    (strip_assume_tac o REWRITE_RULE [abi_decoder_coherent_tuple_iff]) >>
  `(^dest_sum) ts = type_memory_bytes ce (TupleT ts)` by
    simp_tac bool_ss [type_memory_bytes_def] >>
  drule_all abi_malformed_tuple_capacity >> strip_tac >>
  `EVERY (assignable_type env) ts` by fs[assignable_type_def, SF ETA_ss] >>
  `?avs. has_types (vyper_to_abi_types env ts) avs` by
    (qpat_assum `?av. has_type (vyper_to_abi_type env (TupleT ts)) av`
       (qx_choose_then `av` assume_tac) >>
     Cases_on `av` >> fs[Once vyper_to_abi_type_def, has_type_def] >>
     goal_assum (drule_at Any)) >>
  rule_assum_tac (SIMP_RULE bool_ss [LET_THM, TAKE_LENGTH_ID_rwt]) >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [abi_decoder_tuple_infos]) >>
  mp_tac (Q.INST [`pos` |-> `b_op`, `outsz` |-> `type_memory_bytes ce (TupleT ts)`,
                   `par` |-> `TupleT ts`,
                   `dyn` |-> `EXISTS (is_abi_dynamic ce.ce_struct_fields) ts`]
                 malformed_table_scanned_abort_mode) >>
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt, LESS_EQ_REFL] >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_simp_tac bool_ss [LESS_EQ_REFL]])) >>
  disch_then ACCEPT_TAC
QED

Theorem malformed_tuple_table_joint[local]:
  (^valid_child) /\ (^member_reject) ts /\
  (^parent_inputs) (TupleT ts) tv ==> (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_tuple_table_joint_mode)
QED

Theorem malformed_fixed_table_joint_mode[local]:
  (^(at_retaint valid_child)) /\ (^(at_retaint member_reject)) (REPLICATE n t) /\
  (^parent_inputs) (ArrayT t (Fixed n)) tv ==> (^(at_retaint abort)) s G tn
Proof
  simp_tac bool_ss [LET_THM] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `L = LENGTH xs /\ b < dimword (:256) /\ LENGTH xs < dimword (:256) /\
   type_memory_bytes ce (ArrayT t (Fixed n)) < dimword (:256)` by
    (qhdtm_assum `abi_malformed_entry`
      (strip_assume_tac o REWRITE_RULE [abi_malformed_entry_def, abi_malformed_allocated_window_def]) >>
     `L = LENGTH xs` by
       (qpat_assum `mem_bytes_at _ _ _ = xs` (mp_tac o AP_TERM ``LENGTH:word8 list -> num``) >>
        simp[LENGTH_mem_bytes_at]) >>
     simp[]) >>
  `(^source_table) ce env sf (ArrayT t (Fixed n)) b (REPLICATE n t)` by
    (qspecl_then [`ce`,`env`,`sf`,`ArrayT t (Fixed n)`,`tv`,`xs`,`b`] mp_tac
       malformed_aggregate_first_bad_child >>
     simp_tac bool_ss [LET_THM, vyperASTTheory.type_case_def, vyperASTTheory.bound_case_def, ADD_CLAUSES] >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     simp_tac bool_ss []) >>
  qpat_assum `abi_decoder_coherent _ _ _ (ArrayT _ _) _`
    (strip_assume_tac o REWRITE_RULE [abi_decoder_coherent_array_iff]) >>
  `(^dest_sum) (REPLICATE n t) = type_memory_bytes ce (ArrayT t (Fixed n))` by
    simp_tac bool_ss [type_memory_bytes_def, map_replicate, SUM_REPLICATE] >>
  drule_all_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) abi_malformed_array_capacity >>
  `(^head_sum) (REPLICATE n t) < dimword (:256)` by
    simp[map_replicate, SUM_REPLICATE] >>
  `?tvs. LIST_REL (abi_decoder_coherent ce env sf) (REPLICATE n t) tvs` by
    (rename1 `abi_decoder_coherent ce env sf t etv` >>
     qexists_tac `REPLICATE n etv` >> simp[LIST_REL_REPLICATE_same]) >>
  `EVERY (assignable_type env) (REPLICATE n t)` by
    fs[assignable_type_def, EVERY_REPLICATE] >>
  `?avs. has_types (vyper_to_abi_types env (REPLICATE n t)) avs` by
    (qpat_assum `?av. has_type (vyper_to_abi_type env (ArrayT t (Fixed n))) av`
       (qx_choose_then `av` assume_tac) >>
     qpat_x_assum `has_type _ av` mp_tac >> Cases_on `av` >>
     simp_tac (srw_ss()) [has_type_def, valid_length_def, LET_THM, vyper_to_abi_types_MAP,
                         map_replicate] >>
     strip_tac >> qpat_assum `LENGTH _ = n` (SUBST1_TAC o SYM) >>
     goal_assum (drule_at Any)) >>
  rule_assum_tac (SIMP_RULE bool_ss [LET_THM, TAKE_LENGTH_ID_rwt]) >>
  qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
    (assume_tac o REWRITE_RULE [abi_decoder_fixed_array_infos]) >>
  mp_tac (Q.INST [`pos` |-> `b_op`, `outsz` |-> `type_memory_bytes ce (ArrayT t (Fixed n))`,
                   `par` |-> `ArrayT t (Fixed n)`, `ts` |-> `REPLICATE n t`,
                   `dyn` |-> `is_abi_dynamic ce.ce_struct_fields t`]
                 malformed_table_scanned_abort_mode) >>
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt, LESS_EQ_REFL] >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_simp_tac bool_ss [LESS_EQ_REFL]])) >>
  disch_then ACCEPT_TAC
QED

Theorem malformed_fixed_table_joint[local]:
  (^valid_child) /\ (^member_reject) (REPLICATE n t) /\
  (^parent_inputs) (ArrayT t (Fixed n)) tv ==> (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_fixed_table_joint_mode)
QED

Theorem malformed_struct_table_joint_mode[local]:
  ((\env sf. (^(at_retaint valid_child))) (env \\ nsid) (sf \\ nsid_to_string nsid)) /\
  (!args. FLOOKUP env nsid = SOME (StructArgs args) ==>
    (\env sf. (^(at_retaint member_reject)) (MAP SND args)) (env \\ nsid) (sf \\ nsid_to_string nsid)) /\
  (^parent_inputs) (StructT nsid) tv ==> (^(at_retaint abort)) s G tn
Proof
  simp_tac bool_ss [LET_THM] >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `L = LENGTH xs /\ b < dimword (:256) /\ LENGTH xs < dimword (:256) /\
   type_memory_bytes ce (StructT nsid) < dimword (:256)` by
    (qhdtm_assum `abi_malformed_entry`
      (strip_assume_tac o REWRITE_RULE [abi_malformed_entry_def, abi_malformed_allocated_window_def]) >>
     `L = LENGTH xs` by
       (qpat_assum `mem_bytes_at _ _ _ = xs` (mp_tac o AP_TERM ``LENGTH:word8 list -> num``) >>
        simp[LENGTH_mem_bytes_at]) >>
     simp[]) >>
  qpat_assum `abi_decoder_coherent _ _ _ (StructT _) _`
    (strip_assume_tac o REWRITE_RULE [abi_decoder_coherent_struct_iff]) >>
  `(^source_table) ce (env \\ nsid) (sf \\ nsid_to_string nsid) (StructT nsid) b (MAP SND args)` by
    (qspecl_then [`ce`,`env`,`sf`,`StructT nsid`,`tv`,`xs`,`b`] mp_tac
       malformed_aggregate_first_bad_child >>
     simp_tac bool_ss [LET_THM, vyperASTTheory.type_case_def, ADD_CLAUSES] >>
     (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     asm_simp_tac bool_ss [optionTheory.SOME_11, type_args_11]) >>
  `LENGTH tvs = LENGTH args` by metis_tac[LIST_REL_LENGTH, LENGTH_MAP] >>
  `type_memory_size_list tvs = type_memory_bytes ce (StructT nsid)` by
    (qpat_assum `abi_decoder_header ce env (StructT nsid) tv`
       (mp_tac o cj 2 o REWRITE_RULE [abi_decoder_header_def]) >>
     asm_simp_tac bool_ss [valueEncodingTheory.type_memory_size_def, type_memory_size_fields_zip, LENGTH_MAP]) >>
  `(^dest_sum) (MAP SND args) = type_memory_bytes ce (StructT nsid)` by
    (BETA_TAC >> drule abi_decoder_member_infos_layout >>
     disch_then (mp_tac o SYM o CONJUNCT2) >> asm_rewrite_tac[]) >>
  drule_all abi_malformed_struct_capacity >> strip_tac >>
  `EVERY (assignable_type (env \\ nsid)) (MAP SND args)` by
    fs[assignable_type_def, EVERY_MAP, combinTheory.o_DEF] >>
  `?avs. has_types (vyper_to_abi_types (env \\ nsid) (MAP SND args)) avs` by
    (qpat_assum `?av. has_type (vyper_to_abi_type env (StructT nsid)) av`
       (qx_choose_then `av` assume_tac) >>
     qpat_x_assum `has_type _ av` mp_tac >> Cases_on `av` >>
     asm_simp_tac (srw_ss()) [has_type_def, Once vyper_to_abi_type_def] >>
     strip_tac >> goal_assum (drule_at Any)) >>
  drule abi_caller_struct_map_field_types >> strip_tac >>
  drule abi_decoder_struct_infos >>
  disch_then (fn th =>
    qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
      (assume_tac o REWRITE_RULE [th])) >>
  qpat_assum `MAP (FST o SND) fields = MAP SND args` (fn th =>
    qpat_x_assum `compile_abi_decode_to_buf _ _ _ _ _ _ _ = _`
      (assume_tac o REWRITE_RULE [th])) >>
  qpat_assum `!args. FLOOKUP _ _ = SOME (StructArgs args) ==> _`
    (qspec_then `args` mp_tac) >>
  asm_simp_tac bool_ss [] >> disch_then assume_tac >>
  qpat_x_assum `L = LENGTH xs` SUBST_ALL_TAC >>
  rule_assum_tac (SIMP_RULE bool_ss [LET_THM, TAKE_LENGTH_ID_rwt]) >>
  mp_tac (Q.INST [`pos` |-> `b_op`, `outsz` |-> `type_memory_bytes ce (StructT nsid)`,
                   `L` |-> `LENGTH (xs:word8 list)`,
                   `par` |-> `StructT nsid`, `ts` |-> `MAP SND (args:(string # type) list)`,
                   `env` |-> `env \\ nsid`, `sf` |-> `sf \\ nsid_to_string nsid`,
                   `dyn` |-> `EXISTS (is_abi_dynamic ce.ce_struct_fields) (MAP SND (args:(string # type) list))`]
                 malformed_table_scanned_abort_mode) >>
  simp_tac bool_ss [LET_THM, TAKE_LENGTH_ID_rwt, LESS_EQ_REFL] >>
  (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, asm_simp_tac bool_ss [LESS_EQ_REFL]])) >>
  disch_then ACCEPT_TAC
QED

Theorem malformed_struct_table_joint[local]:
  ((\env sf. (^valid_child)) (env \\ nsid) (sf \\ nsid_to_string nsid)) /\
  (!args. FLOOKUP env nsid = SOME (StructArgs args) ==>
    (\env sf. (^member_reject) (MAP SND args)) (env \\ nsid) (sf \\ nsid_to_string nsid)) /\
  (^parent_inputs) (StructT nsid) tv ==> (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_struct_table_joint_mode)
QED

(* The coherent induction hypothesis for a child. *)
val reject_ih = ``\ce env sf ty tv. !H0 output b_op hi st en func ctx cenv cx es
  dstid live B L xs b d s ceiling bytes G tn lo PG.
  abi_decoder_coherent ce env sf ty tv /\ abi_decode_bytes_widths env ty /\
  compile_abi_decode_to_buf (Var output) b_op MLOAD (Lit 0w) hi
    (type_to_abi_dec_info sf ce ty) st = ((),en) /\
  fn_has_code st en func /\ fn_inst_ids_distinct func /\
  (?av. has_type (vyper_to_abi_type env ty) av) /\
  assignable_type env ty /\ type_memory_size tv < dimword(:256) /\
  abi_size_bound sf ty < dimword(:256) /\
  (^entry) st en b_op output b d (type_memory_bytes ce ty) s /\
  (case type_to_abi_dec_info sf ce ty of DecPrimWord clamp => b+32 <= L | _ => T) /\
  fresh_vars_wrt ceiling s /\ en.cs_next_var <= ceiling.cs_next_var /\
  ~s.vs_halted /\ s.vs_current_bb = st.cs_current_bb /\
  s.vs_inst_idx = LENGTH st.cs_current_insts /\
  bytes = (^source_view) ty b /\ (^malformed_view) ty bytes /\
  (^guarded_ghosts) b_op b output (type_memory_bytes ce ty) s G tn
    ((^short_anchor) (type_to_abi_dec_info sf ce ty) b s) ==>
  (^abort) s G tn``;

Theorem malformed_table_members_specialize_mode[local]:
  LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\
  EVERY (\(t,tv). (^(at_retaint reject_ih)) ce env sf t tv) (ZIP (ts,tvs)) /\
  fn_inst_ids_distinct func ==> (^(at_retaint member_reject)) ts
Proof
  simp_tac bool_ss [] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule LIST_REL_LENGTH >> strip_tac >>
  rename1 `MEM ty ts` >> rename1 `abi_decoder_coherent ce env sf ty tv` >>
  `?j. j < LENGTH ts /\ EL j ts = ty` by metis_tac[MEM_EL] >>
  `abi_decoder_coherent ce env sf ty (EL j tvs)` by
    (fs[LIST_REL_EL_EQN] >> first_x_assum (qspec_then `j` mp_tac) >> simp[]) >>
  `EL j tvs = tv` by metis_tac[abi_decoder_coherent_header, abi_decoder_header_def, optionTheory.SOME_11] >>
  `MEM (ty,tv) (ZIP (ts,tvs))` by
    (`j < LENGTH (ZIP (ts,tvs))` by simp[LENGTH_ZIP] >>
     drule_then mp_tac EL_MEM >> simp[EL_ZIP]) >>
  qpat_x_assum `EVERY _ (ZIP (ts,tvs))`
    (qspec_then `(ty,tv)` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
  asm_simp_tac (srw_ss()) [] >> disch_then (mk_asm "reject") >>
  rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  asm "reject" drule_all >> simp[]
QED

Theorem malformed_table_members_specialize[local]:
  LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\
  EVERY (\(t,tv). (^reject_ih) ce env sf t tv) (ZIP (ts,tvs)) /\
  fn_inst_ids_distinct func ==> (^member_reject) ts
Proof
  ACCEPT_TAC (REWRITE_RULE [] (Q.INST [`retaint` |-> `F`] malformed_table_members_specialize_mode))
QED

(* H6 supplies the immediate coherent children in constructor order. *)
Theorem malformed_table_first_failure_joint_mode:
  (^parent_inputs) par tv /\
  ((?ts tvs. par = TupleT ts /\ tv = TupleTV tvs /\
      LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\
      EVERY (\(t,v). (^(at_retaint reject_ih)) ce env sf t v) (ZIP (ts,tvs))) \/
   (?nsid args tvs. par = StructT nsid /\ tv = StructTV (ZIP (MAP FST args,tvs)) /\
      FLOOKUP env nsid = SOME (StructArgs args) /\
      LIST_REL (abi_decoder_coherent ce (env \\ nsid) (sf \\ nsid_to_string nsid))
        (MAP SND args) tvs /\
      EVERY (\(t,v). (^(at_retaint reject_ih)) ce (env \\ nsid) (sf \\ nsid_to_string nsid) t v)
        (ZIP (MAP SND args,tvs))) \/
   (?t n etv. par = ArrayT t (Fixed n) /\ tv = ArrayTV etv (Fixed n) /\
      (^(at_retaint reject_ih)) ce env sf t etv)) ==>
  (^(at_retaint abort)) s G tn
Proof
  simp_tac bool_ss [] >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qpat_x_assum `(?ts tvs. par = TupleT ts /\ _) \/ _` strip_assume_tac
  >- (qpat_x_assum `par = TupleT _` SUBST_ALL_TAC >>
      `(^(at_retaint valid_child))` by (BETA_TAC >> MATCH_ACCEPT_TAC (BETA_RULE malformed_table_valid_child_mode)) >>
      `(^(at_retaint member_reject)) ts` by
        (mp_tac malformed_table_members_specialize_mode >> simp_tac bool_ss [] >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
      rule_assum_tac (SIMP_RULE bool_ss []) >>
      mp_tac malformed_tuple_table_joint_mode >> simp_tac bool_ss [] >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
      disch_then ACCEPT_TAC)
  >- (qpat_x_assum `par = StructT _` SUBST_ALL_TAC >>
      `((\env sf. (^(at_retaint valid_child))) (env \\ nsid) (sf \\ nsid_to_string nsid))` by
        (BETA_TAC >> MATCH_ACCEPT_TAC (BETA_RULE malformed_table_valid_child_mode)) >>
      `!args'. FLOOKUP env nsid = SOME (StructArgs args') ==>
        (\env sf. (^(at_retaint member_reject)) (MAP SND args')) (env \\ nsid) (sf \\ nsid_to_string nsid)` by
        (rpt strip_tac >> `args' = args` by gvs[optionTheory.SOME_11, type_args_11] >>
         qpat_x_assum `args' = args` SUBST_ALL_TAC >>
         mp_tac (Q.INST [`env` |-> `env \\ nsid`, `sf` |-> `sf \\ nsid_to_string nsid`,
                          `ts` |-> `MAP SND (args:(string # type) list)`]
                         malformed_table_members_specialize_mode) >>
         simp_tac bool_ss [] >>
         (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
      rule_assum_tac (SIMP_RULE bool_ss []) >>
      mp_tac malformed_struct_table_joint_mode >> simp_tac bool_ss [] >>
      (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC) >>
  qpat_x_assum `par = ArrayT _ (Fixed _)` SUBST_ALL_TAC >>
  `(^(at_retaint valid_child))` by (BETA_TAC >> MATCH_ACCEPT_TAC (BETA_RULE malformed_table_valid_child_mode)) >>
  `abi_decoder_coherent ce env sf t etv` by
    fs[abi_decoder_coherent_array_iff] >>
  `(^(at_retaint member_reject)) (REPLICATE n t)` by
    (mp_tac (Q.INST [`ts` |-> `REPLICATE n t`, `tvs` |-> `REPLICATE n etv`]
                     malformed_table_members_specialize_mode) >>
     simp_tac bool_ss [] >>
     (impl_tac >-
       (conj_tac >- simp[LIST_REL_REPLICATE_same] >>
        conj_tac >-
          (simp_tac bool_ss [vyperMiscTheory.ZIP_REPLICATE, EVERY_REPLICATE] >>
           disj2_tac >> CONV_TAC pairLib.GEN_BETA_CONV >> first_assum ACCEPT_TAC) >>
        rpt conj_tac >> first_assum ACCEPT_TAC)) >>
     disch_then ACCEPT_TAC) >>
  rule_assum_tac (SIMP_RULE bool_ss []) >>
  mp_tac malformed_fixed_table_joint_mode >> simp_tac bool_ss [] >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> disch_then ACCEPT_TAC
QED

Theorem malformed_table_first_failure_joint:
  (^parent_inputs) par tv /\
  ((?ts tvs. par = TupleT ts /\ tv = TupleTV tvs /\
      LIST_REL (abi_decoder_coherent ce env sf) ts tvs /\
      EVERY (\(t,v). (^reject_ih) ce env sf t v) (ZIP (ts,tvs))) \/
   (?nsid args tvs. par = StructT nsid /\ tv = StructTV (ZIP (MAP FST args,tvs)) /\
      FLOOKUP env nsid = SOME (StructArgs args) /\
      LIST_REL (abi_decoder_coherent ce (env \\ nsid) (sf \\ nsid_to_string nsid))
        (MAP SND args) tvs /\
      EVERY (\(t,v). (^reject_ih) ce (env \\ nsid) (sf \\ nsid_to_string nsid) t v)
        (ZIP (MAP SND args,tvs))) \/
   (?t n etv. par = ArrayT t (Fixed n) /\ tv = ArrayTV etv (Fixed n) /\
      (^reject_ih) ce env sf t etv)) ==>
  (^abort) s G tn
Proof
  ACCEPT_TAC (Q.INST [`retaint` |-> `F`] malformed_table_first_failure_joint_mode)
QED
