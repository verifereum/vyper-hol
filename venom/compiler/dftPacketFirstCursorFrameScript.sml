Theory dftPacketFirstCursorFrame
Ancestors
  dftPacketFirstBodyFrame dftRunRel
  dftPacketRowAlignment dftGasFromListTraceDefs
  venomInst list rich_list sorting

(* The common pseudo prefix is not part of the scheduled body. Every
   instruction crossed by the first scheduled instruction is independent
   of its operand definitions. *)
Theorem dft_packet_first_cursor_frame:
  dft_fn_rel sf tf /\
  lookup_block lbl sf.fn_blocks = SOME bb /\
  lookup_block lbl tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ (pre ++ obs::post) /\
  bt.bb_instructions = ps ++ obs::later /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (pre ++ obs::post) /\
  EVERY (\i. ~is_terminator i.inst_opcode) pre /\
  FOLDR (dft_exec_cons fuel C) OK pre (entry with vs_gas_readings := gs) = OK u ==>
  (!op. MEM op obs.inst_operands ==> eval_operand op u = eval_operand op entry) /\
  u.vs_initial_fmp = entry.vs_initial_fmp
Proof
  strip_tac >>
  `MEM bb sf.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `EVERY (\x. ~dft_must_order x obs) (TAKE (LENGTH pre) (pre ++ obs::post))` by
    (irule dft_packet_first_body_prefix_unordered >>
     rpt (conj_tac >- (first_assum ACCEPT_TAC ORELSE simp[EL_LENGTH_APPEND_0])) >>
     qexistsl [`bb`,`bt`,`lbl`,`ps`,`sf`,`tf`,`later`] >>
     rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `EVERY (\x. ~is_terminator x.inst_opcode /\ ~dft_must_order x obs) pre` by
    fs[TAKE_LENGTH_APPEND,EVERY_CONJ] >>
  drule_all dft_packet_native_prefix_observation_frame >>
  simp[gasOracleReplayTheory.gas_eval_operand]
QED

Theorem dft_packet_fresh_singleton_first_frame:
  !F. row_eval = (\F C owner (bb,e,z) s.
    case eval_phis s bb.bb_instructions of
      OK sp =>
       (gas_events_block (F-e) C owner
         (bb with bb_instructions :=
           TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions ++ z)
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions),
        FOLDR (dft_exec_cons (F-e) C) OK z
         (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
    | other => ([],other)) /\
  plan_eval = (\F C owner plan entry.
    FOLDL (\(es,r) row.
      case r of
        OK s => (es ++ FST (row_eval F C owner row s), SND (row_eval F C owner row s))
      | other => (es,other)) ([],OK entry) plan) /\
  dft_fn_rel csf ctf /\
  cb.bb_instructions = cps ++ cxs /\ cbt.bb_instructions = cps ++ cys /\
  EVERY (\i. is_pseudo i.inst_opcode) cps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) cxs /\
  EVERY (\i. ~is_pseudo i.inst_opcode) cys /\
  lookup_block child_entry.vs_current_bb csf.fn_blocks = SOME cb /\
  lookup_block child_entry.vs_current_bb ctf.fn_blocks = SOME cbt /\
  eval_phis child_entry (cps ++ cys) = OK csp /\
  FOLDR (dft_exec_cons g C8) OK
    (DROP (phi_prefix_length (cps ++ cys)) cps)
    (csp with vs_inst_idx := phi_prefix_length (cps ++ cys)) = OK be /\
  be.vs_inst_idx = LENGTH cps /\ q < LENGTH cxs /\ cys <> [] /\ ci = HD cys /\
  EVERY (\i. ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE) (TAKE q cxs) /\
  z = DROP (phi_prefix_length cb.bb_instructions) cps ++ TAKE q cxs /\
  plan_eval F C7 csf.fn_name [(cb,SUC d,z)]
     (child_entry with vs_gas_readings := gs_child ++ tail) = (events,OK u) /\
  EL q cxs = ci ==>
  (!op. MEM op ci.inst_operands ==> eval_operand op u = eval_operand op be) /\
  u.vs_initial_fmp = be.vs_initial_fmp
Proof
  qx_gen_tac `fuel` >> strip_tac >>
  `FOLDR (dft_exec_cons (fuel-SUC d) C7) OK (TAKE q cxs)
     (be with vs_gas_readings := gs_child ++ tail) = OK u` by
    (qpat_assum `plan_eval _ _ _ _ _ = _` mp_tac >>
     qpat_assum `plan_eval = _` (fn th => rewrite_tac[th]) >>
     qpat_assum `row_eval = _` (fn th => rewrite_tac[th]) >>
     simp[] >> strip_tac >>
     irule dft_packet_row_body_success >> simp[] >>
     goal_assum (drule_at (Pat `FOLDR _ _ _ _ = OK be`)) >>
     goal_assum (drule_at (Pat `eval_phis _ _ = OK csp`)) >>
     simp[] >>
     qpat_x_assum `_ = (events,OK u)` mp_tac >>
     qpat_assum `cb.bb_instructions = _` (fn th => rewrite_tac[th]) >>
     Cases_on `eval_phis (child_entry with vs_gas_readings := gs_child ++ tail) (cps ++ cxs)` >>
     gvs[]) >>
  `cxs = TAKE q cxs ++ ci::DROP (SUC q) cxs` by
    metis_tac[TAKE_DROP_SUC,APPEND,APPEND_ASSOC] >>
  `cys = ci::TL cys` by (Cases_on `cys` >> gvs[]) >>
  irule dft_packet_first_cursor_frame >>
  goal_assum (drule_at (Pat `FOLDR _ _ _ _ = OK u`)) >>
  qexistsl_tac [`cb`, `cbt`, `TL cys`, `child_entry.vs_current_bb`,
    `DROP (SUC q) cxs`, `cps`, `csf`, `ctf`] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >-
    (qpat_assum `cb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `cxs = TAKE q cxs ++ _` (fn th => pure_rewrite_tac[GSYM th]) >> REFL_TAC)) >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `cxs = TAKE q cxs ++ _` (fn th => pure_rewrite_tac[GSYM th]) >>
  fs[EVERY_CONJ]
QED
