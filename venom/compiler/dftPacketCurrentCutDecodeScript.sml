Theory dftPacketCurrentCutDecode
Ancestors
  dftFinitePacket dftPacketCommonOracle dftDecodeReadPacketIntegration
  dftPacketKeyMap dftContractGas dftGasFromListTraceDefs dftGasInvCrossingProbe dftRunRel
  decodeAbortDefs decodeAbortBlock[qualified] decodeStopReach[qualified] dftDecodePairedRead[qualified] frameJointTransition venomInst venomWf list rich_list finite_map

  dftPacketPseudoNextClauses[qualified,ignore_grammar]
  dftPacketOperationalPrefix[qualified]
  dftPacketRootedSegmentStop dftIndexedExec venomExecSemantics gasEvents venomState arithmetic
Theorem dft_packet_current_cut_decode_read:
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
  qspecl_then [`N`,`C7`,`C8`,`root_sf`,`root_tf`,`root_entry`,`j`,`obs`,
    `acts`,`blocks`,`calls`,`ms_tab`,`es_tab`,`ks_tab`,`rooted_eval`,`p`,`d`,
    `stk`,`PG`,`G`,`tn`,`fn`,`inst`,`s`,`oms`,`om`,`hs`,`h`,`raw_slots`,`sites`,
    `unused`,`sf`,`inc`,`entry`,`order`,`bb`,`bt`,`ps`,`xs`,`ys`,`sched`,`in_state`,
    `h0`,`be`,`hbe`,`pos`,`q`,`F'`,`kgss`,`tail`,`u`]
    mp_tac dft_packet_current_cut_paired_oracle >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac >>
  qspecl_then [`C7`,`C8`,`sf`,`fn`,`bb`,`bt`,`bb.bb_label`,`ps`,
    `TAKE q xs`,`inst`,`DROP (SUC q) xs`,`TAKE pos ys`,`inst`,
    `DROP (SUC pos) ys`,`be`,`u`,`s`,`FLAT kgss ++ tail`,`p`,`d`,
    `F'-d`,`N-d`,`orc`] mp_tac dft_packet_native_decode_read >>
  impl_tac >-
    (map_every (fn pat => qpat_assum pat (fn th => pure_rewrite_tac[GSYM th]))
       [`xs = TAKE q xs ++ _`, `ys = TAKE pos ys ++ _`] >>
     rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE REFL_TAC)) >>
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

Triviality decode_read_native_abort_segment:
  lookup_block u.vs_current_bb sf.fn_blocks = SOME bb /\
  decode_read_at sf inst u ==>
  !fuel C. ?k reason post.
    u.vs_inst_idx + k <= LENGTH bb.bb_instructions /\
    (!owner. gas_events_block fuel C owner
       (bb with bb_instructions := TAKE (u.vs_inst_idx + k) bb.bb_instructions) u = []) /\
    EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
                i.inst_opcode <> GAS)
      (TAKE k (DROP u.vs_inst_idx bb.bb_instructions)) /\
    FOLDR (dft_exec_cons fuel C) OK
      (TAKE k (DROP u.vs_inst_idx bb.bb_instructions)) u = Abort reason post
Proof
  strip_tac >> rpt gen_tac >>
  `get_instruction bb u.vs_inst_idx = SOME inst /\
   MEM inst.inst_opcode [MLOAD; ILOAD; SHA3]` by
    metis_tac[decode_read_at_def, optionTheory.SOME_11] >>
  `u.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL u.vs_inst_idx bb.bb_instructions = inst` by gvs[get_instruction_def] >>
  drule_all decode_read_at_window >> simp[] >> strip_tac >>
  rename1 `step_inst_base _ u = OK t` >>
  rename1 `inst.inst_outputs = [out]` >>
  `?v. update_var out v t = t` by
    (drule_all decodeAbortDefsTheory.decode_read_step_result >>
     strip_tac >> qexists_tac `w` >> simp[update_var_def, finite_mapTheory.FUPDATE_EQ]) >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
  `u.vs_inst_idx < m /\ m < LENGTH bb.bb_instructions` by
    fs[read_window_anchored_def] >>
  qabbrev_tac `k = SUC (m - u.vs_inst_idx)` >>
  `u.vs_inst_idx + k <= LENGTH bb.bb_instructions /\ 0 < k` by
    (simp[Abbr `k`] >> decide_tac) >>
  qabbrev_tac `cut = bb with bb_instructions := TAKE (u.vs_inst_idx + k) bb.bb_instructions` >>
  `LENGTH cut.bb_instructions = u.vs_inst_idx + k /\
    DROP u.vs_inst_idx cut.bb_instructions = TAKE k (DROP u.vs_inst_idx bb.bb_instructions)` by
    simp[Abbr `cut`, LENGTH_TAKE_EQ, DROP_TAKE] >>
  qabbrev_tac `suffix = TAKE (m - u.vs_inst_idx)
    (DROP (SUC u.vs_inst_idx) bb.bb_instructions)` >>
  `get_instruction cut u.vs_inst_idx = SOME inst` by
    simp[Abbr `cut`, get_instruction_def, EL_TAKE] >>
  `!i. i < LENGTH suffix ==>
    get_instruction cut (SUC u.vs_inst_idx + i) = SOME (EL i suffix)` by
    (simp[Abbr `cut`, Abbr `suffix`, LENGTH_TAKE_EQ, get_instruction_def, EL_TAKE, EL_DROP] >>
     simp[Abbr `k`, LENGTH_TAKE, LENGTH_DROP, arithmeticTheory.MIN_DEF] >>
     rpt strip_tac >> (conj_tac >- decide_tac) >>
     simp[arithmeticTheory.ADD_COMM]) >>
  `?post. exec_block fuel C cut u = Abort Revert_abort post /\
    !owner. gas_events_block fuel C owner cut u = []` by
    (mp_tac (Q.INST [`bb` |-> `cut`, `s` |-> `u`, `u` |-> `t`,
       `suffix` |-> `suffix`, `fuel` |-> `fuel`, `ctx` |-> `C`]
       decodeAbortBlockTheory.decode_read_block_observations) >> simp[] >>
     disch_then (qx_choose_then `post` strip_assume_tac) >>
     qexists_tac `post` >> simp[]) >>
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> GAS)
    (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` by
    (`DROP u.vs_inst_idx bb.bb_instructions =
       inst::DROP (SUC u.vs_inst_idx) bb.bb_instructions` by simp[DROP_CONS_EL] >>
     simp[Abbr `k`, GSYM markerTheory.Abbrev_def] >>
     conj_tac >- fs[MEM, is_terminator_def] >>
     irule EVERY_MONOTONIC >>
     qexists_tac `\i. pure_decode_opcode i.inst_opcode \/ i.inst_opcode = ASSERT \/
       i.inst_opcode = NOP /\ i.inst_operands = [] /\ i.inst_outputs = []` >>
     conj_tac >- metis_tac[decodeStopReachTheory.decode_opcode_silent] >>
     simp[Abbr `suffix`, dftDecodePairedReadTheory.anchored_window_opcodes]) >>
  `TAKE k (DROP u.vs_inst_idx cut.bb_instructions) =
    TAKE k (DROP u.vs_inst_idx bb.bb_instructions)` by simp[TAKE_TAKE] >>
  qspecl_then [`fuel`,`C`,`sf.fn_name`,`cut`,`u`,`k`]
    mp_tac dftPacketOperationalPrefixTheory.dft_packet_block_prefix_operational >>
  impl_tac >-
    (simp[] >> fs[EVERY_MEM]) >>
  qpat_assum `TAKE k (DROP u.vs_inst_idx cut.bb_instructions) = _`
    (fn th => PURE_REWRITE_TAC [th]) >>
  disch_then (CONJUNCTS_THEN assume_tac) >>
  `~(?v. FOLDR (dft_exec_cons fuel C) OK
      (TAKE k (DROP u.vs_inst_idx bb.bb_instructions)) u = OK v)` by
    (strip_tac >>
     qpat_assum `!t. FOLDR _ _ _ _ = OK t ==> _` (drule_then strip_assume_tac) >>
     rename1 `v'.vs_inst_idx = u.vs_inst_idx + k` >>
     `exec_block fuel C cut v' = Error "block not terminated"` by
       (once_rewrite_tac[exec_block_def] >> simp[get_instruction_def]) >>
     fs[]) >>
  qexistsl [`k`,`Revert_abort`,`post`] >>
  conj_tac >- decide_tac >>
  conj_tac >-
    (PURE_ONCE_REWRITE_TAC [arithmeticTheory.ADD_COMM] >>
     qpat_assum `Abbrev (cut = _)`
       (PURE_REWRITE_TAC o single o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `~(?v. FOLDR _ _ _ _ = OK v)` (fn stopped =>
    qpat_assum `_ ==> exec_block fuel C cut u = _ /\ _`
      (mp_tac o cj 1 o C MATCH_MP stopped)) >>
  simp[]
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
  `EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE)
    (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` by
    (qpat_assum `EVERY _ (TAKE k (DROP u.vs_inst_idx bb.bb_instructions))` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> simp[EVERY_MEM]) >>
  qspecl_then [`fuel`,`C`,`row_eval`,`plan_eval`,`call_setup`,`rooted_eval`,`plan_ok`,`levels_ok`,
    `levels`,`paths`,`incoming`,`root_fn`,`entry`,`pre`,`sf`,`rows`,`bb`,`e`,`z`,`E`,`u`,`k`,
    `Abort reason post`] mp_tac dft_packet_rooted_segment_stop >>
  (impl_tac >- (rpt conj_tac >> (first_assum ACCEPT_TAC ORELSE simp[NoAsms]))) >>
  qpat_assum `!owner. gas_events_block _ _ owner _ _ = []`
    (qspec_then `sf.fn_name` (fn th => simp[NoAsms,th]))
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
  drule_all dftPacketPseudoNextClausesTheory.dft_packet_last_cut >> strip_tac >>
  qexists_tac `pre` >> simp[]
QED
