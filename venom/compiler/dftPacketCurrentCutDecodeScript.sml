Theory dftPacketCurrentCutDecode
Ancestors
  dftFinitePacket dftPacketCommonOracle dftDecodeReadPacketIntegration
  dftPacketKeyMap dftContractGas dftGasFromListTraceDefs dftGasInvCrossingProbe dftRunRel
  decodeAbortDefs frameJointTransition venomInst venomWf list rich_list finite_map

  dftPacketRootedSegmentStop dftIndexedExec venomExecSemantics gasEvents venomState arithmetic
Libs
  stepInstBaseLib

Theorem dft_packet_current_cut_decode_read[local]:
  !N C7 C8 root_sf root_tf root_entry j obs acts blocks calls ms_tab es_tab ks_tab
    rooted_eval p d stk PG G tn fn inst s oms om hs h raw_slots sites unused
    sf inc entry order bb bt ps xs ys sched in_state h0 be hbe pos q F' kgss tail u.
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst s oms om hs h) raw_slots sites unused /\
  FLOOKUP acts p = SOME (sf,fn,inc,entry,order,NONE,NONE) /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE) /\
  q = EL pos sched /\ q < LENGTH xs /\ inv_memory_observation inst.inst_opcode /\
  N <= F' /\
  LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w))
    (TAKE q (THE (FLOOKUP ms_tab (p,d)))) kgss /\
  FOLDR (dft_exec_cons (F'-d) C7) OK (TAKE q xs)
    (be with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
  (decode_read_at sf inst u ==> decode_read_at fn inst s)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all dft_packet_current_prefix_observations >> strip_tac >>
  qhdtm_assum `dft_focus_packet_rel`
    (strip_assume_tac o REWRITE_RULE [dft_focus_packet_rel_def]) >>
  qpat_x_assum `JointConfig _ _ _ _ _ _ _ _ _ _ _ = _`
    (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o SRULE []) >>
  qpat_x_assum `(j,obs) = _`
    (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o SRULE []) >>
  qpat_assum `FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE)` (fn row =>
    qpat_x_assum `FLOOKUP blocks (p,d) = SOME (bb',bt',ps',xs',ys',rho',
      in_state',h0',body_entry,count',OK s,F,NONE)`
      (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o
        PURE_REWRITE_RULE [row,optionTheory.SOME_11,pairTheory.PAIR_EQ])) >>
  qpat_assum `FLOOKUP acts p = SOME (sf,fn,inc,entry,order,NONE,NONE)` (fn act =>
    qpat_x_assum `FLOOKUP acts p = SOME (sf',fn,inc',entry',order'',NONE,NONE)`
      (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o SRULE [act])) >>
  qpat_x_assum `case SOME (be,hbe) of NONE => _ | SOME v => _`
    (strip_assume_tac o SRULE []) >>
  qpat_x_assum `!bb bt ps xs ys rho in_state h0 be hbe count sf inc entry order.
    FLOOKUP acts p = _ /\ _ ==> _` drule_all >> strip_tac >>
  `EL q xs = inst /\ EVERY (\i. ~is_terminator i.inst_opcode) (TAKE q xs) /\
   (!r. r < q /\ (EL r xs).inst_opcode = INVOKE ==> MEM r (TAKE pos sched))` by
    (qpat_assum `q = EL pos sched` SUBST1_TAC >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `FLOOKUP acts p = SOME (sf,fn,inc,entry,order,NONE,NONE)` (fn act =>
    qpat_x_assum `!a e bb bt ps xs ys row_order in_state h0 body_entry count front closed brest.
      FLOOKUP blocks (a,e) = _ ==> _` (fn th =>
        qpat_assum `FLOOKUP blocks (p,d) =
          SOME (bb,bt,ps,xs,ys,sched,in_state,h0,SOME (be,hbe),pos,OK s,F,NONE)`
          (strip_assume_tac o SRULE [act] o MATCH_MP th))) >>
  qpat_x_assum `!a sf tf inc entry order res nrest.
    FLOOKUP acts a = _ ==> MEM sf C7.ctx_functions /\ _`
    (fn th => qpat_assum `FLOOKUP acts p = SOME (sf,fn,inc,entry,order,NONE,NONE)`
      (strip_assume_tac o MATCH_MP th)) >>
  `MEM bb sf.fn_blocks /\ MEM bt fn.fn_blocks` by
    (qpat_assum `lookup_block bb.bb_label sf.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `lookup_block bb.bb_label fn.fn_blocks = SOME bt` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[livenessTransferProofsTheory.lookup_block_mem]) >>
  `wf_function fn` by
    (qpat_assum `LIST_REL (\f g. g = dft_fn f) _ _` mp_tac >>
     qpat_assum `MEM sf C7.ctx_functions` mp_tac >>
     qpat_assum `fn = dft_fn sf` mp_tac >>
     qpat_assum `o1_ctx_shape C8` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     `MEM fn C8.ctx_functions` by (drule_all LIST_REL_MEM_IMP >> simp[]) >>
     metis_tac[o1_ctx_shape_wf_functions, EVERY_MEM]) >>
  `bb_well_formed bt` by
    (qpat_assum `wf_function fn` mp_tac >> qpat_assum `MEM bt fn.fn_blocks` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> metis_tac[venomWfTheory.wf_function_def]) >>
  `?ms. FLOOKUP ms_tab (p,d) = SOME ms` by
    (qpat_assum `FDOM blocks = FDOM ms_tab` mp_tac >>
     qpat_assum `FLOOKUP blocks (p,d) = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     Cases_on `FLOOKUP ms_tab (p,d)` >> gvs[FLOOKUP_DEF]) >>
  `LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE q ms) kgss` by
    (qpat_assum `LIST_REL (LIST_REL _) (TAKE q (THE (FLOOKUP ms_tab (p,d)))) kgss` mp_tac >>
     qpat_assum `FLOOKUP ms_tab (p,d) = SOME ms` (fn th => simp[NoAsms,th])) >>
  `?ess. FLOOKUP es_tab (p,d) = SOME ess` by
    (qpat_assum `FDOM blocks = FDOM es_tab` mp_tac >>
     qpat_assum `FLOOKUP blocks (p,d) = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     Cases_on `FLOOKUP es_tab (p,d)` >> gvs[FLOOKUP_DEF]) >>
  `?ks. FLOOKUP ks_tab (p,d) = SOME ks` by
    (qpat_assum `FDOM blocks = FDOM ks_tab` mp_tac >>
     qpat_assum `FLOOKUP blocks (p,d) = _` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     Cases_on `FLOOKUP ks_tab (p,d)` >> gvs[FLOOKUP_DEF]) >>
  qpat_x_assum `!a e bb bt ps xs ys rho in_state h0 be hbe count front closed brest ms ess ks.
    FLOOKUP blocks (a,e) = _ /\ _ ==> _` drule_all >> strip_tac >>
  qpat_x_assum `!sf tf inc entry order res nrest. FLOOKUP acts p = _ ==> _` drule_all >>
  strip_tac >>
  qpat_x_assum `!F k kgss tail. _ ==> _`
    (qspecl_then [`F'`, `q`, `kgss`, `tail`] mp_tac) >>
  impl_tac >- simp[] >> strip_tac >>
  qpat_x_assum `!u. FOLDR _ _ _ _ = OK u ==> _` drule >> strip_tac >>
  drule_all dft_packet_retained_prefix_lookup >>
  disch_then (qspec_then `q` assume_tac) >>
  `LIST_REL (\slot w. slot = NONE \/ slot = SOME w)
    (FLAT (TAKE q ms)) (FLAT kgss)` by
    (qpat_assum `LIST_REL (LIST_REL _) (TAKE q ms) kgss` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> strip_tac >>
     drule dft_packet_flat_prefix_lookup >>
     disch_then (qspec_then `LENGTH (TAKE q ms)` mp_tac) >>
     drule LIST_REL_LENGTH >> simp[]) >>
  `ALL_DISTINCT (FLAT (TAKE q ks))` by
    (`ALL_DISTINCT (FLAT (TAKE q ks) ++ FLAT (DROP q ks))` by
       (pure_rewrite_tac[GSYM FLAT_APPEND, TAKE_DROP] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `ALL_DISTINCT (_ ++ _)`
       (mp_tac o REWRITE_RULE [ALL_DISTINCT_APPEND]) >> simp[NoAsms]) >>
  drule_all dft_packet_common_oracle >> strip_tac >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (TAKE pos ys)` by
    (qpat_assum `bb_well_formed bt` mp_tac >>
     qpat_assum `bt.bb_instructions = ps ++ ys` mp_tac >>
     qpat_assum `pos < LENGTH ys` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     gvs[venomWfTheory.bb_well_formed_def] >>
     simp[EVERY_EL, EL_TAKE] >> rpt strip_tac >>
     qpat_x_assum `!i. i < _ /\ is_terminator _ ==> _`
       (qspec_then `LENGTH ps + n` mp_tac) >>
     simp[EL_APPEND2] >> decide_tac) >>
  `xs = TAKE q xs ++ inst::DROP (SUC q) xs` by
    (qpat_assum `q < LENGTH xs` mp_tac >>
     qpat_assum `EL q xs = inst` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     drule TAKE_DROP_SUC >> simp[]) >>
  `ys = TAKE pos ys ++ inst::DROP (SUC pos) ys` by
    (qpat_assum `pos < LENGTH ys` mp_tac >>
     qpat_assum `inst = EL pos ys` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     drule TAKE_DROP_SUC >> simp[]) >>
  `FOLDR (dft_exec_cons (N-d) C8) OK (TAKE pos ys) be = OK s` by
    (qpat_assum `!F. N <= F ==> FOLDR _ _ _ _ = _`
      (qspec_then `N` mp_tac) >> simp[NoAsms]) >>
  `LENGTH (TAKE q xs) = q /\ LENGTH (TAKE pos ys) = pos` by simp[] >>
  qspecl_then [`C7`,`C8`,`sf`,`fn`,`bb`,`bt`,`bb.bb_label`,`ps`,
    `TAKE q xs`,`inst`,`DROP (SUC q) xs`,`TAKE pos ys`,`inst`,
    `DROP (SUC pos) ys`,`be`,`u`,`s`,`FLAT kgss ++ tail`,`p`,`d`,
    `F'-d`,`N-d`,
    `\key. case ALOOKUP (obs ++ ZIP (FLAT (TAKE q ks),FLAT kgss)) key of
      NONE => 0w | SOME w => w`] mp_tac dft_packet_native_decode_read >>
  (impl_tac >-
    (qpat_assum `xs = TAKE q xs ++ _` (fn th => pure_rewrite_tac[GSYM th]) >>
     qpat_assum `ys = TAKE pos ys ++ _` (fn th => pure_rewrite_tac[GSYM th]) >>
     qpat_assum `LENGTH (TAKE q xs) = q` (fn th => pure_rewrite_tac[th]) >>
     qpat_assum `LENGTH (TAKE pos ys) = pos` (fn th => pure_rewrite_tac[th]) >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[NoAsms]))) >>
  disch_then ACCEPT_TAC
QED

Theorem dft_packet_rooted_current_cut_decode_read:
  !N C7 C8 root_sf root_tf root_entry j obs acts blocks calls ms_tab es_tab ks_tab
    rooted_eval p d stk PG G tn fn inst st oms om hs h raw_slots sites unused sf inc
    entry order bb bt ps xs ys sched hin h0 be hbe pos q z cuts levels Mcut fuel gs tail events u.
  dft_focus_packet_rel N C7 C8 root_sf root_tf root_entry (j,obs)
    acts blocks calls ms_tab es_tab ks_tab rooted_eval p d
    (JointConfig stk PG G tn fn inst st oms om hs h) raw_slots sites unused /\
  FLOOKUP acts p = SOME (sf,fn,inc,entry,order,NONE,NONE) /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,hin,h0,SOME (be,hbe),pos,OK st,F,NONE) /\
  q = EL pos sched /\ inv_memory_observation inst.inst_opcode /\
  q < LENGTH xs /\ z = DROP (phi_prefix_length bb.bb_instructions) ps ++ TAKE q xs /\
  MAP (\(ai,ds,ei,qi,zi). ai) cuts =
    REVERSE (GENLIST (\i. DROP i p) (SUC (LENGTH p))) /\
  LENGTH cuts = LENGTH levels /\
  (!i ai ds ei qi zi.
    i < LENGTH cuts /\ EL i cuts = (ai,ds,ei,qi,zi) ==>
    ?sfi tfi inci enti orderi resi nresti bbi bti psi xsi ysi rhoi
      ini hi bei counti fronti closedi resti later.
      FLOOKUP acts ai = SOME (sfi,tfi,inci,enti,orderi,resi,nresti) /\
      FLOOKUP blocks (ai,ei) =
        SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti) /\
      orderi = ds ++ ei::later /\
      (if SUC i = LENGTH cuts then
        ai = p /\ ei = d /\ qi = q /\ zi = z
      else
        ?cid call_h b0 done_at_call child_entry ret.
          EL (SUC i) (MAP (\(aj,djs,ej,qj,zj). aj) cuts) = (ei,cid)::ai /\
          FLOOKUP calls (ai,ei,cid) =
            SOME (qi,call_h,b0,done_at_call,child_entry,ret) /\
          qi < LENGTH xsi /\ (EL qi xsi).inst_id = cid /\
          zi = DROP (phi_prefix_length bbi.bb_instructions) psi ++ TAKE qi xsi /\
          EVERY (\x. ~is_terminator x.inst_opcode) (TAKE qi xsi) /\
          (!r. r < qi /\ (EL r xsi).inst_opcode = INVOKE ==>
            MEM r done_at_call)) /\
      EL i levels =
        (sfi,
         MAP (\f. (FST (THE (FLOOKUP blocks (ai,f))),f,
           DROP (phi_prefix_length (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)
             (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)) ds ++
           [(bbi,ei,zi)],
         if SUC i = LENGTH cuts then NONE else SOME (EL qi xsi))) /\
  Mcut = FLAT (MAP (\(ai,ds,ei,qi,zi).
    FLAT (MAP (\f. FLAT (THE (FLOOKUP ms_tab (ai,f)))) ds) ++
    FLAT (TAKE qi (THE (FLOOKUP ms_tab (ai,ei))))) cuts) /\
  N <= fuel /\ LIST_REL (\slot w. slot = NONE \/ slot = SOME w) Mcut gs /\
  rooted_eval fuel C7 levels (root_entry with vs_gas_readings := gs ++ tail) =
    (events,OK u) ==>
  (decode_read_at sf inst u ==> decode_read_at fn inst st)
Proof
  rpt gen_tac >> strip_tac >>
  `FDOM ms_tab = FDOM ms_tab` by REFL_TAC >>
  `!key old new. FLOOKUP ms_tab key = SOME old /\ FLOOKUP ms_tab key = SOME new ==>
      LIST_REL (LIST_REL (\old new. old = NONE \/ old = new)) old new` by
    (POP_ASSUM_LIST (K all_tac) >> rw[] >> gvs[] >>
     irule EVERY2_refl >> simp[EVERY2_refl]) >>
  drule_all_then strip_assume_tac
    (dft_packet_cut_row_alignment |> SPEC_ALL |> Q.INST [`W` |-> `ms_tab`]) >>
  qspecl_then [`N`,`C7`,`C8`,`root_sf`,`root_tf`,`root_entry`,`j`,`obs`,
    `acts`,`blocks`,`calls`,`ms_tab`,`es_tab`,`ks_tab`,`rooted_eval`,`p`,`d`,
    `stk`,`PG`,`G`,`tn`,`fn`,`inst`,`st`,`oms`,`om`,`hs`,`h`,`raw_slots`,`sites`,
    `unused`,`sf`,`inc`,`entry`,`order`,`bb`,`bt`,`ps`,`xs`,`ys`,`sched`,`hin`,
    `h0`,`be`,`hbe`,`pos`,`q`,`fuel`,`kgss`,`tail`,`u`]
    mp_tac dft_packet_current_cut_decode_read >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then ACCEPT_TAC
QED

Triviality pure_decode_fold_abort:
  !xs s fuel C. pure_decode_run xs s ==>
    ?reason post. FOLDR (dft_exec_cons fuel C) OK xs s = Abort reason post
Proof
  Induct >> simp[pure_decode_run_def] >>
  rpt gen_tac >> strip_tac
  >- (gvs[decode_fault_at_def, dft_exec_cons_def, step_inst_non_invoke] >>
      stepInstBaseLib.with_opcode_clause gvs) >>
  `h.inst_opcode <> INVOKE /\ ~is_terminator h.inst_opcode` by
    gvs[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def] >>
  simp[dft_exec_cons_def, step_inst_non_invoke] >>
  first_x_assum drule >> simp[]
QED

Triviality decode_opcode_silent:
  pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
  i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = [] ==>
  ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS
Proof
  Cases_on `i.inst_opcode` >>
  simp[pure_decode_opcode_def, operand_only_opcode_def, is_terminator_def]
QED

Triviality decode_read_native_abort_segment:
  lookup_block u.vs_current_bb sf.fn_blocks = SOME bb /\
  decode_read_at sf inst u ==>
  !fuel C. ?k reason post.
    u.vs_inst_idx + k <= LENGTH bb.bb_instructions /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
                i.inst_opcode <> GAS)
      (TAKE k (DROP u.vs_inst_idx bb.bb_instructions)) /\
    FOLDR (dft_exec_cons fuel C) OK
      (TAKE k (DROP u.vs_inst_idx bb.bb_instructions)) u = Abort reason post
Proof
  strip_tac >> rpt gen_tac >>
  qpat_x_assum `decode_read_at _ _ _` mp_tac >>
  pure_rewrite_tac[decode_read_at_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `bb0` (map_every assume_tac o CONJUNCTS))) >>
  `bb0 = bb` by
    (qpat_assum `lookup_block u.vs_current_bb sf.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `lookup_block u.vs_current_bb sf.fn_blocks = SOME bb0` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[]) >>
  qpat_x_assum `bb0 = bb` SUBST_ALL_TAC >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions /\
   (EL u.vs_inst_idx bb.bb_instructions).inst_opcode = inst.inst_opcode /\
   EL u.vs_inst_idx bb.bb_instructions = inst` by gvs[get_instruction_def] >>
  qpat_x_assum `decode_abort_prefix_at _ _` mp_tac >>
  qpat_assum `EL u.vs_inst_idx bb.bb_instructions = inst` (fn eq =>
    qpat_assum `u.vs_inst_idx < LENGTH bb.bb_instructions` (fn idx =>
      qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` (fn opcodes =>
        simp_tac bool_ss [decode_abort_prefix_at_def,eq,idx,opcodes]))) >>
  strip_tac >>
  rename1 `step_inst_base _ u = OK t` >>
  rename1 `inst.inst_outputs = [out]` >>
  `?v. update_var out v t = t` by
    (qpat_assum `step_inst_base _ u = OK t` mp_tac >>
     qpat_assum `inst.inst_outputs = [out]` mp_tac >>
     qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[NoAsms] >> rpt strip_tac >>
     stepInstBaseLib.with_opcode_clause gvs >>
     gvs[exec_read1_def, AllCaseEqs(), update_var_def] >>
     metis_tac[finite_mapTheory.FUPDATE_EQ]) >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
  drule pure_decode_fold_abort >>
  disch_then (qspecl_then [`fuel`,`C`] strip_assume_tac) >>
  qexistsl [`SUC (m - u.vs_inst_idx)`,`reason`,`post`] >>
  `u.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions` by
    fs[read_window_anchored_def] >>
  `DROP u.vs_inst_idx bb.bb_instructions =
   inst::DROP (SUC u.vs_inst_idx) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  `~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> GAS` by
    (qpat_assum `MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` mp_tac >>
     simp[NoAsms] >> strip_tac >> simp[is_terminator_def]) >>
  `step_inst fuel C inst u = OK t` by
    (qpat_assum `inst.inst_opcode <> INVOKE` (fn th => simp[NoAsms,step_inst_non_invoke,th]) >>
     first_assum ACCEPT_TAC) >>
  simp[dft_exec_cons_def] >>
  qpat_assum `read_window_anchored _ _ _` mp_tac >>
  POP_ASSUM_LIST (fn ths => MAP_EVERY mp_tac (List.filter
    (fn th => can (match_term ``(p:num) < (q:num)``) (concl th)) ths)) >>
  simp[read_window_anchored_def, EVERY_EL] >>
  rpt strip_tac >>
  simp[EL_TAKE, EL_DROP] >>
  `n + SUC u.vs_inst_idx <= m /\ u.vs_inst_idx < n + SUC u.vs_inst_idx` by decide_tac >>
  qpat_assum `!p. _ ==> _` (qspec_then `n + SUC u.vs_inst_idx` mp_tac) >>
  (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (mp_tac o MATCH_MP decode_opcode_silent o CONJUNCT1) >>
  simp[] >> gvs[EL_TAKE,EL_DROP]
QED

Triviality gas_events_no_gas_or_invoke:
  !xs s bb fuel C owner.
    DROP s.vs_inst_idx bb.bb_instructions = xs /\
    EVERY (\i. i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE) xs ==>
    gas_events_block fuel C owner bb s = []
Proof
  Induct >> rpt gen_tac >>
  once_rewrite_tac[gas_events_block_def]
  >- (simp[get_instruction_def, DROP_EQ_NIL] >> metis_tac[NOT_LESS]) >>
  strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >>
     `LENGTH bb.bb_instructions <= s.vs_inst_idx` by decide_tac >>
     `DROP s.vs_inst_idx bb.bb_instructions = []` by simp[DROP_EQ_NIL] >>
     gvs[]) >>
  `get_instruction bb s.vs_inst_idx = SOME h /\
   DROP (SUC s.vs_inst_idx) bb.bb_instructions = xs` by
    fs[DROP_CONS_EL, get_instruction_def] >>
  fs[gas_events_step_def] >>
  Cases_on `step_inst fuel C h s` >> simp[] >>
  Cases_on `is_terminator h.inst_opcode` >> simp[] >>
  first_x_assum irule >> simp[]
QED

Theorem dft_packet_rooted_decode_read_stop:
  !fuel C row_eval plan_eval call_setup rooted_eval plan_ok levels_ok
    levels paths incoming root_fn entry pre sf rows bb e z E u inst.
  row_eval = (\fuel C owner (bb,e,z) s.
    case eval_phis s bb.bb_instructions of
      OK sp =>
       (gas_events_block (fuel-e) C owner
         (bb with bb_instructions :=
           TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions ++ z)
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions),
        FOLDR (dft_exec_cons (fuel-e) C) OK z
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
    | other => ([],other)) /\
  plan_eval = (\fuel C owner plan entry.
    FOLDL (\(es,r) row.
      case r of
        OK s => (es ++ FST (row_eval fuel C owner row s), SND (row_eval fuel C owner row s))
      | other => (es,other)) ([],OK entry) plan) /\
  call_setup = (\C c s.
    case decode_invoke c of
      NONE => Error "invoke: bad operand format"
    | SOME (nm,ops) =>
      case lookup_function nm C.ctx_functions of
        NONE => Error "invoke: function not found"
      | SOME callee =>
        case eval_operands ops s of
          NONE => Error "invoke: undefined argument"
        | SOME args =>
          case setup_callee callee args s of
            NONE => Error "invoke: empty function"
          | SOME cs => OK cs) /\
  rooted_eval = (\fuel C levels entry.
    FOLDL (\(prior,r) (sf,plan,call).
      case r of
        OK ent =>
         (prior ++ FST (plan_eval fuel C sf.fn_name plan ent),
          case SND (plan_eval fuel C sf.fn_name plan ent) of
            OK caller =>
              (case call of NONE => OK caller | SOME c => call_setup C c caller)
          | other => other)
      | other => (prior,other)) ([],OK entry) levels) /\
  plan_ok = (\fuel C sf a plan entry.
    plan <> [] /\
    MAP (\(bb,e,z). e) plan =
      GENLIST (\r. a + SUC r) (LENGTH plan) /\
    (!r bb e z. r < LENGTH plan /\ EL r plan = (bb,e,z) ==>
      e <= fuel /\ MEM bb sf.fn_blocks /\
      (if SUC r < LENGTH plan then
        bb.bb_instructions <> [] /\
        EVERY (\i. ~is_terminator i.inst_opcode) (FRONT bb.bb_instructions) /\
        is_terminator (LAST bb.bb_instructions).inst_opcode /\
        ~MEM (LAST bb.bb_instructions).inst_opcode [RET;RETFMP;DRET] /\
        z = DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions
       else
        LENGTH z < LENGTH (DROP (phi_prefix_length bb.bb_instructions)
          bb.bb_instructions) /\
        z = TAKE (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
          bb.bb_instructions) /\
        EVERY (\i. ~is_terminator i.inst_opcode) z)) /\
    (!r bb e z es s.
      r < LENGTH plan /\ EL r plan = (bb,e,z) /\
      plan_eval fuel C sf.fn_name (TAKE r plan) entry = (es,OK s) ==>
      lookup_block s.vs_current_bb sf.fn_blocks = SOME bb /\
      (0 < r ==> ~s.vs_halted))) /\
  levels_ok = (\fuel C levels paths incoming root_fn root_entry root_path root_depth.
    levels <> [] /\ LENGTH paths = LENGTH levels /\
    LENGTH incoming = LENGTH levels /\
    HD paths = root_path /\ HD incoming = root_depth /\
    FST (HD levels) = root_fn /\
    (!i sf plan call.
      i < LENGTH levels /\ EL i levels = (sf,plan,call) ==>
      plan <> [] /\
      (!prior ent.
        rooted_eval fuel C (TAKE i levels) root_entry = (prior,OK ent) ==>
        plan_ok fuel C sf (EL i incoming) plan ent) /\
      (if SUC i < LENGTH levels then
        ?c nm ops bb e z.
          call = SOME c /\ LAST plan = (bb,e,z) /\
          c = EL (LENGTH z) (DROP (phi_prefix_length bb.bb_instructions)
            bb.bb_instructions) /\
          c.inst_opcode = INVOKE /\ decode_invoke c = SOME (nm,ops) /\
          lookup_function nm C.ctx_functions = SOME (FST (EL (SUC i) levels)) /\
          EL (SUC i) incoming = e /\
          EL (SUC i) paths = (e,c.inst_id)::EL i paths
       else call = NONE))) /\
  levels_ok fuel C levels paths incoming root_fn entry [] 0 /\
  levels = pre ++ [(sf,rows ++ [(bb,e,z)],NONE)] /\
  rooted_eval fuel C levels entry = (E,OK u) /\
  lookup_block u.vs_current_bb sf.fn_blocks = SOME bb /\
  decode_read_at sf inst u ==>
  ?reason post.
    run_blocks fuel C root_fn entry = Abort reason post /\
    gas_events_blocks fuel C root_fn entry = E
Proof
  rpt gen_tac >> strip_tac >>
  qpat_assum `decode_read_at sf inst u` (fn read =>
    qpat_assum `lookup_block u.vs_current_bb sf.fn_blocks = SOME bb` (fn lookup =>
      mp_tac (MATCH_MP decode_read_native_abort_segment (CONJ lookup read)))) >>
  disch_then (qspecl_then [`fuel-e`,`C`] strip_assume_tac) >>
  qexistsl [`reason`,`post`] >>
  `gas_events_block (fuel-e) C sf.fn_name
    (bb with bb_instructions := TAKE (u.vs_inst_idx + k) bb.bb_instructions) u = []` by
    (irule gas_events_no_gas_or_invoke >>
     qexists_tac `TAKE k (DROP u.vs_inst_idx bb.bb_instructions)` >>
     conj_tac >-
       simp[NoAsms,DROP_TAKE] >>
     qpat_assum `EVERY _ (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
    (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` by
    (qpat_assum `EVERY _ (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM]) >>
  qspecl_then [`fuel`,`C`,`row_eval`,`plan_eval`,`call_setup`,`rooted_eval`,`plan_ok`,`levels_ok`,
    `levels`,`paths`,`incoming`,`root_fn`,`entry`,`pre`,`sf`,`rows`,`bb`,`e`,`z`,`E`,`u`,`k`,
    `Abort reason post`] mp_tac dft_packet_rooted_segment_stop >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[NoAsms]))) >>
  qpat_assum `gas_events_block _ _ _ _ _ = []` (fn th => simp[NoAsms,th])
QED

Theorem dft_packet_final_cut_rows:
  FLOOKUP acts p = SOME (sf,tf,inc,entry,order,res,nrest) /\
  FLOOKUP blocks (p,d) =
    SOME (bb,bt,ps,xs,ys,sched,hin,h0,body_opt,pos,fr,closed,brest) /\
  MAP (\(ai,ds,ei,qi,zi). ai) cuts =
    REVERSE (GENLIST (\i. DROP i p) (SUC (LENGTH p))) /\
  LENGTH cuts = LENGTH levels /\
  (!i ai ds ei qi zi.
    i < LENGTH cuts /\ EL i cuts = (ai,ds,ei,qi,zi) ==>
    ?sfi tfi inci enti orderi resi nresti bbi bti psi xsi ysi rhoi
      ini hi bei counti fronti closedi resti later.
      FLOOKUP acts ai = SOME (sfi,tfi,inci,enti,orderi,resi,nresti) /\
      FLOOKUP blocks (ai,ei) =
        SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti) /\
      orderi = ds ++ ei::later /\
      (if SUC i = LENGTH cuts then
        ai = p /\ ei = d /\ qi = q /\ zi = z
      else
        ?cid call_h b0 done_at_call child_entry ret.
          EL (SUC i) (MAP (\(aj,djs,ej,qj,zj). aj) cuts) = (ei,cid)::ai /\
          FLOOKUP calls (ai,ei,cid) =
            SOME (qi,call_h,b0,done_at_call,child_entry,ret) /\
          qi < LENGTH xsi /\ (EL qi xsi).inst_id = cid /\
          zi = DROP (phi_prefix_length bbi.bb_instructions) psi ++ TAKE qi xsi /\
          EVERY (\x. ~is_terminator x.inst_opcode) (TAKE qi xsi) /\
          (!r. r < qi /\ (EL r xsi).inst_opcode = INVOKE ==>
            MEM r done_at_call)) /\
      EL i levels =
        (sfi,
         MAP (\f. (FST (THE (FLOOKUP blocks (ai,f))),f,
           DROP (phi_prefix_length (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)
             (FST (THE (FLOOKUP blocks (ai,f)))).bb_instructions)) ds ++
           [(bbi,ei,zi)],
         if SUC i = LENGTH cuts then NONE else SOME (EL qi xsi))) ==>
  ?pre rows. levels = pre ++ [(sf,rows ++ [(bb,d,z)],NONE)]
Proof
  strip_tac >>
  `cuts <> [] /\ levels <> []` by
    (qpat_assum `MAP _ cuts = REVERSE _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     qpat_assum `LENGTH cuts = LENGTH levels` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> Cases_on `cuts` >> Cases_on `levels` >> simp[]) >>
  `?past row. cuts = past ++ [row]` by
    (qexistsl [`FRONT cuts`,`LAST cuts`] >>
     sym_tac >> irule APPEND_FRONT_LAST >> first_assum ACCEPT_TAC) >>
  PairCases_on `row` >>
  `LENGTH past < LENGTH cuts /\ SUC (LENGTH past) = LENGTH cuts /\
    EL (LENGTH past) cuts = (row0,row1,row2,row3,row4)` by
    (qpat_assum `cuts = past ++ _` (fn th => simp[NoAsms,th,EL_APPEND2])) >>
  qpat_assum `!i ai ds ei qi zi. i < LENGTH cuts /\ EL i cuts = _ ==>
      ?sfi tfi inci enti orderi resi nresti
       bbi bti psi xsi ysi rhoi ini hi bei counti fronti closedi resti later. _`
    (drule_all_then (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS))) >>
  qpat_assum `SUC (LENGTH past) = LENGTH cuts` (fn last =>
    qpat_x_assum `if SUC (LENGTH past) = LENGTH cuts then _ else _`
      (MAP_EVERY SUBST_ALL_TAC o CONJUNCTS o REWRITE_RULE[last])) >>
  qpat_assum `FLOOKUP acts p = SOME (sf,tf,inc,entry,order,res,nrest)` (fn a =>
    qpat_assum `FLOOKUP blocks (p,d) = SOME (bb,bt,ps,xs,ys,sched,hin,h0,body_opt,pos,fr,closed,brest)` (fn b =>
      qpat_x_assum `FLOOKUP acts p = SOME (sfi,tfi,inci,enti,orderi,resi,nresti)`
        (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o
          PURE_REWRITE_RULE [a,optionTheory.SOME_11,pairTheory.PAIR_EQ]) >>
      qpat_x_assum `FLOOKUP blocks (p,d) = SOME (bbi,bti,psi,xsi,ysi,rhoi,ini,hi,bei,counti,fronti,closedi,resti)`
        (MAP_EVERY (SUBST_ALL_TAC o SYM) o CONJUNCTS o
          PURE_REWRITE_RULE [b,optionTheory.SOME_11,pairTheory.PAIR_EQ]))) >>
  `?pre level. levels = pre ++ [level]` by
    (qexistsl [`FRONT levels`,`LAST levels`] >>
     sym_tac >> irule APPEND_FRONT_LAST >> first_assum ACCEPT_TAC) >>
  `LENGTH pre = LENGTH past` by
    (qpat_assum `LENGTH cuts = LENGTH levels` mp_tac >>
     map_every (fn pat => qpat_assum pat (fn th => rewrite_tac[th]))
       [`cuts = past ++ _`,`levels = pre ++ _`] >> simp[NoAsms]) >>
  qpat_x_assum `EL (LENGTH past) levels = _` mp_tac >>
  map_every (fn pat => qpat_assum pat (fn th => rewrite_tac[th]))
    [`levels = pre ++ _`,`SUC (LENGTH past) = LENGTH cuts`] >>
  qpat_assum `LENGTH pre = LENGTH past` (fn th => rewrite_tac[GSYM th]) >>
  simp[NoAsms,EL_APPEND2] >> disch_then SUBST_ALL_TAC >>
  qexists_tac `pre` >> simp[NoAsms]
QED
