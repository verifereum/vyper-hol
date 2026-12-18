Theory dftPacketCallReplayFromSetup
Ancestors
  dftPacketCallOldReplay dftPacketCallFreshReplay dftPacketTableSplice
  list rich_list finite_map arithmetic

(* The fresh caller comparison is a separate semantic handoff.  Growing the
   call path only transports replay and leaves it valid for old prefixes. *)
Theorem dft_packet_call_replay_from_setup:
  !(acts:((num # num) list,
      ir_function # ir_function # num # venom_state # num list #
      exec_result option # bytes32 list option) fmap)
    (blocks:(((num # num) list # num),
      basic_block # basic_block # instruction list # instruction list #
      instruction list # num list # venom_state # num #
      (venom_state # num) option # num # exec_result # bool #
      bytes32 list option) fmap)
    (calls:(gas_event,num # num # venom_state # num list # venom_state #
      (internal_return # venom_state # venom_state) option) fmap)
    (ms_tab:(((num # num) list # num),bytes32 option list list) fmap)
    (es_tab:(((num # num) list # num),(string # num) list list) fmap)
    (ks_tab:(((num # num) list # num),gas_event list list) fmap)
    acts' blocks' calls' ms_tab' es_tab' ks_tab'
    N C7 j p d inst s cnt sched q b
    bb bt ps xs ys in_state h0 be hbe ms
    cs csf ctf cbb cbt cps cxs cys crho has_body s1 cbe cm ce ck.
  b = (d,inst.inst_id)::p /\
  acts' = acts |+ (b,(csf,ctf,d,cs,[SUC d],NONE,NONE)) /\
  blocks' = blocks |+ ((b,SUC d),
    (cbb,cbt,cps,cxs,cys,crho,cs,SUC j,cbe,0,OK s1,F,NONE)) /\
  calls' = calls |+ ((p,d,inst.inst_id),(q,j,s,TAKE cnt sched,cs,NONE)) /\
  FLOOKUP acts b = NONE /\
  (!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest.
    FLOOKUP blocks (a,e) =
      SOME (rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) ==>
    ?owner target incoming ent ord res nrest rm re rk.
      FLOOKUP acts a = SOME(owner,target,incoming,ent,ord,res,nrest) /\
      FLOOKUP ms_tab (a,e) = SOME rm /\ FLOOKUP es_tab (a,e) = SOME re /\
      FLOOKUP ks_tab (a,e) = SOME rk) /\
  (!a e cid cq ch cb done child ret.
    FLOOKUP calls (a,e,cid) = SOME(cq,ch,cb,done,child,ret) ==>
    ?rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest.
      FLOOKUP blocks (a,e) =
        SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest)) /\
  (!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest
      owner target incoming ent ord res nrest rm re rk.
    FLOOKUP blocks (a,e) =
      SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) /\
    FLOOKUP acts a = SOME(owner,target,incoming,ent,ord,res,nrest) /\
    FLOOKUP ms_tab (a,e) = SOME rm /\ FLOOKUP es_tab (a,e) = SOME re /\
    FLOOKUP ks_tab (a,e) = SOME rk ==>
    ((FLOOKUP ms_tab' (a,e) = SOME rm /\
      FLOOKUP es_tab' (a,e) = SOME re /\ FLOOKUP ks_tab' (a,e) = SOME rk) \/
     ?livecid liveq b0 tf bt0 ys0 child_order.
      dft_fn_rel owner tf /\
      lookup_block rb.bb_label owner.fn_blocks = SOME rb /\
      lookup_block rb.bb_label tf.fn_blocks = SOME bt0 /\
      rb.bb_instructions = rp ++ rx /\ bt0.bb_instructions = rp ++ ys0 /\
      EVERY (\x. is_pseudo x.inst_opcode) rp /\
      EVERY (\x. ~is_pseudo x.inst_opcode) rx /\ LENGTH rx = LENGTH ys0 /\
      PERM rr (COUNT_LIST (LENGTH rx)) /\
      LIST_REL (\q y. q < LENGTH rx /\ y.inst_id = (EL q rx).inst_id /\
        from_block [EL q rx] y) rr ys0 /\
      liveq < LENGTH rx /\ (EL liveq rx).inst_opcode = INVOKE /\
      b0.vs_inst_idx = LENGTH rp + rc /\
      get_instruction bt0 b0.vs_inst_idx = SOME (EL liveq rx) /\
      (a = p \/ ?i h done child.
        i < LENGTH p /\ a = DROP (SUC i) p /\ (e,livecid) = EL i p /\
        FLOOKUP calls (a,e,livecid) = SOME(liveq,h,b0,done,child,NONE)) /\
      (!cid q h b0 done child ret.
        FLOOKUP calls (a,e,cid) = SOME(q,h,b0,done,child,ret) ==>
        q < LENGTH rx /\ (EL q rx).inst_opcode = INVOKE /\
        (case ret of
          NONE => MEM ((e,cid)::a) (GENLIST (\k. DROP k p) (SUC (LENGTH p)))
        | SOME triple => MEM q (TAKE rc rr))) /\
      FLOOKUP ms_tab' (a,e) = SOME (LUPDATE
        (FLAT (MAP (\f. FLAT (THE (FLOOKUP ms_tab' ((e,livecid)::a,f)))) child_order)) liveq rm) /\
      FLOOKUP es_tab' (a,e) = SOME (LUPDATE
        (FLAT (MAP (\f. FLAT (THE (FLOOKUP es_tab' ((e,livecid)::a,f)))) child_order)) liveq re) /\
      FLOOKUP ks_tab' (a,e) = SOME (LUPDATE
        (FLAT (MAP (\f. FLAT (THE (FLOOKUP ks_tab' ((e,livecid)::a,f)))) child_order)) liveq rk))) /\
  FLOOKUP ms_tab' (b,SUC d) = SOME cm /\
  FLOOKUP es_tab' (b,SUC d) = SOME ce /\
  FLOOKUP ks_tab' (b,SUC d) = SOME ck /\
  cm = (if has_body then GENLIST (\r.
    if (EL r cxs).inst_opcode = GAS then [NONE] else []) (LENGTH cxs) else []) /\
  ce = (if has_body then GENLIST (\r.
    if (EL r cxs).inst_opcode = GAS then [(csf.fn_name,(EL r cxs).inst_id)] else []) (LENGTH cxs) else []) /\
  ck = (if has_body then GENLIST (\r.
    if (EL r cxs).inst_opcode = GAS then [(b,SUC d,(EL r cxs).inst_id)] else []) (LENGTH cxs) else []) /\
  (!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm re rk
      owner target incoming ent ord res nrest.
    FLOOKUP blocks (a,e) =
      SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) /\
    FLOOKUP ms_tab (a,e) = SOME rm /\ FLOOKUP es_tab (a,e) = SOME re /\
    FLOOKUP ks_tab (a,e) = SOME rk /\
    FLOOKUP acts a = SOME(owner,target,incoming,ent,ord,res,nrest) ==>
    !F k kgss tail.
      N <= F /\ k <= LENGTH rx /\
      EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k rx) /\
      (!q. q < k /\ (EL q rx).inst_opcode = INVOKE ==> MEM q (TAKE rc rr)) /\
      LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE k rm) kgss ==>
      (?extra. FLAT (TAKE k re) =
        gas_events_block (F-e) C7 owner.fn_name
          <|bb_label := rbe.vs_current_bb; bb_instructions :=
            REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
          (rbe with vs_gas_readings := FLAT kgss ++ tail) ++ extra) /\
      (!u. FOLDR (dft_exec_cons (F-e) C7) OK (TAKE k rx)
          (rbe with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
        gas_events_block (F-e) C7 owner.fn_name
          <|bb_label := rbe.vs_current_bb; bb_instructions :=
            REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
          (rbe with vs_gas_readings := FLAT kgss ++ tail) = FLAT (TAKE k re) /\
        u.vs_gas_readings = tail /\
        trace_gas (trace_block a e (F-e) C7 owner
          (rb with bb_instructions := TAKE (LENGTH rp + k) rb.bb_instructions)
          (rbe with vs_gas_readings := FLAT kgss ++ tail)) =
          ZIP (FLAT (TAKE k rk),FLAT kgss) /\
        (!tail'. FOLDR (dft_exec_cons (F-e) C7) OK (TAKE k rx)
            (rbe with vs_gas_readings := FLAT kgss ++ tail') =
              OK (u with vs_gas_readings := tail') /\
          gas_events_block (F-e) C7 owner.fn_name
            <|bb_label := rbe.vs_current_bb; bb_instructions :=
              REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
            (rbe with vs_gas_readings := FLAT kgss ++ tail') = FLAT (TAKE k re)))) /\
  (!a e cid cq ch cb done child ret
      rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm.
    FLOOKUP calls (a,e,cid) = SOME(cq,ch,cb,done,child,ret) /\
    FLOOKUP blocks (a,e) =
      SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) /\
    FLOOKUP ms_tab (a,e) = SOME rm ==>
    !F kgss tail u.
      N <= F /\
      LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE cq rm) kgss /\
      FOLDR (dft_exec_cons (F-e) C7) OK (TAKE cq rx)
        (rbe with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
      (!op. MEM op (EL cq rx).inst_operands ==> eval_operand op u = eval_operand op cb) /\
      (!callee args. setup_callee callee args (u with vs_gas_readings := cb.vs_gas_readings) =
        setup_callee callee args cb)) /\
  cbe = (if has_body then SOME(s1,SUC j) else NONE) /\
  cbb.bb_instructions = cps ++ cxs /\ EVERY (\i. ~is_pseudo i.inst_opcode) cxs /\
  (has_body ==> s1.vs_inst_idx = LENGTH cps) /\
  FLOOKUP blocks (p,d) =
    SOME(bb,bt,ps,xs,ys,sched,in_state,h0,SOME(be,hbe),cnt,OK s,F,NONE) /\
  (!F kgss tail u.
    N <= F /\
    LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE q ms) kgss /\
    FOLDR (dft_exec_cons (F-d) C7) OK (TAKE q xs)
      (be with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
    (!op. MEM op (EL q xs).inst_operands ==> eval_operand op u = eval_operand op s) /\
    (!callee args. setup_callee callee args (u with vs_gas_readings := s.vs_gas_readings) =
      setup_callee callee args s)) /\
  (!ms_final. FLOOKUP ms_tab' (p,d) = SOME ms_final ==>
    TAKE q ms_final = TAKE q ms) ==>
  (!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm re rk
      owner target incoming ent ord res nrest.
    FLOOKUP blocks' (a,e) =
      SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) /\
    FLOOKUP ms_tab' (a,e) = SOME rm /\ FLOOKUP es_tab' (a,e) = SOME re /\
    FLOOKUP ks_tab' (a,e) = SOME rk /\
    FLOOKUP acts' a = SOME(owner,target,incoming,ent,ord,res,nrest) ==>
    !F k kgss tail.
      N <= F /\ k <= LENGTH rx /\
      EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k rx) /\
      (!q. q < k /\ (EL q rx).inst_opcode = INVOKE ==> MEM q (TAKE rc rr)) /\
      LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE k rm) kgss ==>
      (?extra. FLAT (TAKE k re) =
        gas_events_block (F-e) C7 owner.fn_name
          <|bb_label := rbe.vs_current_bb; bb_instructions :=
            REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
          (rbe with vs_gas_readings := FLAT kgss ++ tail) ++ extra) /\
      (!u. FOLDR (dft_exec_cons (F-e) C7) OK (TAKE k rx)
          (rbe with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
        gas_events_block (F-e) C7 owner.fn_name
          <|bb_label := rbe.vs_current_bb; bb_instructions :=
            REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
          (rbe with vs_gas_readings := FLAT kgss ++ tail) = FLAT (TAKE k re) /\
        u.vs_gas_readings = tail /\
        trace_gas (trace_block a e (F-e) C7 owner
          (rb with bb_instructions := TAKE (LENGTH rp + k) rb.bb_instructions)
          (rbe with vs_gas_readings := FLAT kgss ++ tail)) =
          ZIP (FLAT (TAKE k rk),FLAT kgss) /\
        (!tail'. FOLDR (dft_exec_cons (F-e) C7) OK (TAKE k rx)
            (rbe with vs_gas_readings := FLAT kgss ++ tail') =
              OK (u with vs_gas_readings := tail') /\
          gas_events_block (F-e) C7 owner.fn_name
            <|bb_label := rbe.vs_current_bb; bb_instructions :=
              REPLICATE rbe.vs_inst_idx (mk_inst 0 STOP [] []) ++ TAKE k rx|>
            (rbe with vs_gas_readings := FLAT kgss ++ tail') = FLAT (TAKE k re)))) /\
  (!a e cid cq ch cb done child ret
      rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm.
    FLOOKUP calls' (a,e,cid) = SOME(cq,ch,cb,done,child,ret) /\
    FLOOKUP blocks' (a,e) =
      SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rc,rf,rclosed,rest) /\
    FLOOKUP ms_tab' (a,e) = SOME rm ==>
    !F kgss tail u.
      N <= F /\
      LIST_REL (LIST_REL (\slot w. slot = NONE \/ slot = SOME w)) (TAKE cq rm) kgss /\
      FOLDR (dft_exec_cons (F-e) C7) OK (TAKE cq rx)
        (rbe with vs_gas_readings := FLAT kgss ++ tail) = OK u ==>
      (!op. MEM op (EL cq rx).inst_operands ==> eval_operand op u = eval_operand op cb) /\
      (!callee args. setup_callee callee args (u with vs_gas_readings := cb.vs_gas_readings) =
        setup_callee callee args cb))
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  conj_tac >- suspend "rows" >> suspend "calls"
QED

Resume dft_packet_call_replay_from_setup[rows]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rename1 `FLOOKUP blocks' (a,e) =
    SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rcount,rf,rclosed,rest)` >>
  Cases_on `(a,e) = (b,SUC d)` >- suspend "fresh_row" >>
  `FLOOKUP blocks (a,e) =
    SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rcount,rf,rclosed,rest)` by
    (qpat_assum `FLOOKUP blocks' (a,e) = _` mp_tac >>
     qpat_assum `blocks' = _` (fn th => pure_rewrite_tac[th,FLOOKUP_UPDATE]) >>
     IF_CASES_TAC >- metis_tac[] >> simp[]) >>
  `?old_owner old_target old_inc old_ent old_ord old_res old_rest old_m old_e old_k.
    FLOOKUP acts a = SOME(old_owner,old_target,old_inc,old_ent,old_ord,old_res,old_rest) /\
    FLOOKUP ms_tab (a,e) = SOME old_m /\ FLOOKUP es_tab (a,e) = SOME old_e /\
    FLOOKUP ks_tab (a,e) = SOME old_k` by
    (qpat_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest. _` irule >>
     goal_assum (drule_at Any)) >>
  `a <> b` by (strip_tac >> gvs[]) >>
  `FLOOKUP acts a = SOME(owner,target,incoming,ent,ord,res,nrest)` by
    (qpat_assum `FLOOKUP acts' a = _` mp_tac >>
     qpat_assum `acts' = _` (fn th => pure_rewrite_tac[th,FLOOKUP_UPDATE]) >>
     IF_CASES_TAC >- metis_tac[] >> simp[]) >>
  match_mp_tac dft_packet_call_old_U_transport >>
  goal_assum (drule_at (Pat `FLOOKUP ms_tab' (a,e) = SOME rm`)) >>
  goal_assum (drule_at (Pat `FLOOKUP es_tab' (a,e) = SOME re`)) >>
  goal_assum (drule_at (Pat `FLOOKUP ks_tab' (a,e) = SOME rk`)) >>
  qexistsl [`p`, `old_m`, `old_e`, `old_k`, `calls`] >>
  conj_tac
  >- (qpat_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest owner target incoming ent ord res nrest rm re rk. _` irule >>
      simp[] >> conj_tac >> goal_assum (drule_at Any)) >>
  qpat_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm re rk owner target incoming ent ord res nrest. _` match_mp_tac >>
  goal_assum (drule_at (Pat `FLOOKUP blocks (a,e) = _`)) >>
  goal_assum (drule_at (Pat `FLOOKUP acts a = SOME(owner,target,incoming,ent,ord,res,nrest)`)) >>
  simp[]
QED

Resume dft_packet_call_replay_from_setup[fresh_row]:
  `a = b /\ e = SUC d` by gvs[] >>
  `has_body` by
    (qpat_x_assum `FLOOKUP blocks' (a,e) = _` mp_tac >>
     Cases_on `has_body` >> simp[FLOOKUP_UPDATE]) >>
  `s1.vs_inst_idx = LENGTH cps` by metis_tac[] >>
  qpat_x_assum `cm = _` mp_tac >> simp[] >> disch_tac >>
  qpat_x_assum `ce = _` mp_tac >> simp[] >> disch_tac >>
  qpat_x_assum `ck = _` mp_tac >> simp[] >> disch_tac >>
  qpat_x_assum `!a e cid cq ch cb done child ret rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm. _` kall_tac >>
  qpat_x_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest owner target incoming ent ord res nrest rm re rk. _` kall_tac >>
  qpat_x_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm re rk owner target incoming ent ord res nrest. _` kall_tac >>
  qpat_x_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest. _` kall_tac >>
  qpat_x_assum `!a e cid cq ch cb done child ret. _` kall_tac >>
  qpat_assum `cbb.bb_instructions = _`
    (mp_then Any mp_tac dft_packet_call_fresh_child_U) >>
  disch_then assume_tac >>
  gvs[FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> first_x_assum irule >> simp[] >>
  metis_tac[LESS_EQ_REFL]
QED

Resume dft_packet_call_replay_from_setup[calls]:
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rename1 `FLOOKUP blocks' (a,e) =
    SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rcount,rf,rclosed,rest)` >>
  Cases_on `(a,e,cid) = (p,d,inst.inst_id)` >- suspend "fresh_call" >>
  `FLOOKUP calls (a,e,cid) = SOME(cq,ch,cb,done,child,ret)` by
    (qpat_assum `FLOOKUP calls' (a,e,cid) = _` mp_tac >>
     qpat_assum `calls' = _` (fn th => pure_rewrite_tac[th,FLOOKUP_UPDATE]) >>
     IF_CASES_TAC >- metis_tac[] >> simp[]) >>
  qpat_assum `!a e cid cq ch cb done child ret.
    FLOOKUP calls (a,e,cid) = _ ==> ?rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest. _`
    drule >> strip_tac >>
  `?old_owner old_target old_inc old_ent old_ord old_res old_rest old_m old_e old_k.
    FLOOKUP acts a = SOME(old_owner,old_target,old_inc,old_ent,old_ord,old_res,old_rest) /\
    FLOOKUP ms_tab (a,e) = SOME old_m /\ FLOOKUP es_tab (a,e) = SOME old_e /\
    FLOOKUP ks_tab (a,e) = SOME old_k` by
    (qpat_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest.
       FLOOKUP blocks (a,e) = _ ==> ?owner target incoming ent ord res nrest rm re rk. _`
       irule >> goal_assum (drule_at Any)) >>
  `a <> b` by (strip_tac >> gvs[]) >>
  qpat_x_assum `FLOOKUP blocks (a,e) = _` kall_tac >>
  `FLOOKUP blocks (a,e) =
    SOME(rb,rt,rp,rx,ry,rr,ri,rh,SOME(rbe,rbh),rcount,rf,rclosed,rest)` by
    (qpat_assum `FLOOKUP blocks' (a,e) = _` mp_tac >>
     qpat_assum `blocks' = _` (fn th => pure_rewrite_tac[th,FLOOKUP_UPDATE]) >>
     IF_CASES_TAC >- gvs[] >> simp[]) >>
  qpat_assum `!a e rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest owner target incoming ent ord res nrest rm re rk. _`
    (qspecl_then [`a`,`e`] (fn th => drule_all th)) >> disch_then (mk_asm "row_update") >>
  match_mp_tac dft_packet_call_old_Q_transport >>
  goal_assum (drule_at (Pat `FLOOKUP ms_tab' (a,e) = SOME rm`)) >>
  goal_assum (drule_at (Pat `FLOOKUP calls (a,e,cid) = _`)) >>
  qexistsl [`old_owner`, `p`, `rb`, `rp`, `rcount`, `rr`, `old_m`] >>
  conj_tac
  >- (asm_x "row_update" mp_tac >>
      disch_then (DISJ_CASES_THEN2 strip_assume_tac
        (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)))
      >- simp[] >>
      disj2_tac >> goal_assum (drule_at Any) >>
      qexistsl [`b0`, `tf`, `bt0`, `ys0`] >> simp[] >>
      rpt gen_tac >> disch_tac >>
      qpat_assum `!cid q h b0 done child ret. FLOOKUP calls (a,e,cid) = _ ==> _`
        drule >> simp[]) >>
  qpat_assum `!a e cid cq ch cb done child ret rb rt rp rx ry rr ri rh rbe rbh rc rf rclosed rest rm. _`
    match_mp_tac >>
  goal_assum (drule_at (Pat `FLOOKUP blocks (a,e) = _`)) >>
  goal_assum (drule_at (Pat `FLOOKUP calls (a,e,cid) = _`)) >> simp[]
QED

Resume dft_packet_call_replay_from_setup[fresh_call]:
  `p <> b` by (strip_tac >> gvs[]) >>
  map_every (fn pat => qpat_assum pat mp_tac)
    [`(a,e,cid) = (p,d,inst.inst_id)`, `p <> b`,
     `calls' = _`, `blocks' = _`,
     `FLOOKUP calls' (a,e,cid) = _`, `FLOOKUP blocks' (a,e) = _`,
     `FLOOKUP blocks (p,d) = _`, `FLOOKUP ms_tab' (a,e) = _`,
     `!ms_final. FLOOKUP ms_tab' (p,d) = SOME ms_final ==> _`,
     `!F kgss tail u. _ ==> (!op. MEM op (EL q xs).inst_operands ==> _) /\ _`] >>
  POP_ASSUM_LIST (K all_tac) >> rpt disch_tac >> gvs[FLOOKUP_UPDATE] >>
  first_assum ACCEPT_TAC
QED

Finalise dft_packet_call_replay_from_setup
