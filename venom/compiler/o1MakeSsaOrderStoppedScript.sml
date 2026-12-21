Theory o1MakeSsaOrderStopped
Ancestors
  o1MakeSsaOrderPtr makeSsaOrderCuts makeSsaOrderFrame makeSsaOrderDecodeStop
  makeSsaOrderCtx makeSsaOrder venomWf venomInst stateFrame
  ptrDiscipline decodeStopReach o1FrameLockstep contextCodegenRel
  o1ContractSimplifyCfgSrcFrame list

Theorem make_ssa_order_stopped_frame:
  EVERY (\f. wf_function f /\ fn_inst_wf f /\ wf_ssa f) C.ctx_functions /\
  frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
    vs (ordered_ctx C) stk' PG G' tn' fn' i' t ==>
  ?stk G tn fn i s.
    frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn i s /\
    execution_frame t = execution_frame s /\
    (((ptr_state_ok lo G tn fn i s \/ decode_stop G tn fn s) /\
      allocas_from lo s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)) ==>
     (ptr_state_ok lo G' tn' fn' i' t \/ decode_stop G' tn' fn' t) /\
     allocas_from lo t /\ (ctx_has_dalloca (ordered_ctx C) ==> allocas_below_fmp t))
Proof
  strip_tac >>
  qabbrev_tac `Q = \G tn f (i:instruction) s. ~decode_stop G tn f s` >>
  `!G tn f i s. active_inst f i s /\ is_param_opcode i.inst_opcode ==> Q G tn f i s` by
    (simp[Abbr `Q`] >> metis_tac[make_ssa_order_param_no_stop]) >>
  `!PG G tn f i s t ps.
      wf_function f /\ fn_inst_wf f /\ wf_ssa f /\
      make_ssa_order_cut f s t ps /\ active_inst f i s /\ active_inst (ordered_fn f) i t /\
      ~is_param_opcode i.inst_opcode /\
      Q (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn) (ordered_fn f) i t ==>
      Q G tn f i s` by
    (simp[Abbr `Q`] >> metis_tac[make_ssa_order_decode_stop]) >>
  `frame_reachable_while F Q vs (ordered_ctx C) stk' PG G' tn' fn' i' t` by
    simp[Abbr `Q`] >>
  mp_tac (Q.SPECL [`Q`,`vs`,`ordered_ctx C`,`stk'`,`PG`,`G'`,`tn'`,`fn'`,`i'`,`t`]
    make_ssa_order_frame_reachable_while) >>
  asm_simp_tac bool_ss [] >> disch_then (qspec_then `C` mp_tac) >>
  impl_tac >- (rpt conj_tac >> FIRST [REFL_TAC, first_assum ACCEPT_TAC]) >>
  disch_then (qx_choosel_then [`stk`,`G`,`tn`,`fn`,`i`,`s`,`ps`] strip_assume_tac) >>
  `wf_function fn /\ fn_inst_wf fn /\ wf_ssa fn` by fs[EVERY_MEM] >>
  `active_inst (ordered_fn fn) i' t` by
    metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  `ctx_has_dalloca (ordered_ctx C) <=> ctx_has_dalloca C` by
    simp[ctx_has_dalloca_def, EXISTS_MEM, MEM_MAP, PULL_EXISTS,
         fn_insts_def, make_ssa_order_blocks_insts_mem] >>
  `!u. execution_frame t = execution_frame u ==>
    allocas_from lo u /\ (ctx_has_dalloca C ==> allocas_below_fmp u) ==>
    allocas_from lo t /\ (ctx_has_dalloca C ==> allocas_below_fmp t)` by
    (rpt strip_tac >> imp_res_tac execution_frame_fields >>
     fs[allocas_from_def, allocas_below_fmp_def] >> metis_tac[]) >>
  Cases_on `is_param_opcode i'.inst_opcode`
  >- (qexistsl_tac [`stk`,`G`,`tn`,`fn`,`i`,`s`] >>
      drule make_ssa_order_cut_control >> strip_tac >>
      `inst_wf i'` by
        (drule_all make_ssa_order_cut_sorted_location >> strip_tac >>
         `MEM i' (make_ssa_order_block bb).bb_instructions` by
           metis_tac[rich_listTheory.MEM_DROP_IMP, MEM] >>
         `MEM i' bb.bb_instructions` by
           fs[makeSsaDefsTheory.make_ssa_order_block_def, MEM_FILTER] >>
         fs[fn_inst_wf_def] >> metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
      rpt conj_tac
      >- fs[Abbr `Q`]
      >- first_assum ACCEPT_TAC >>
      disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
      >- (disj1_tac >> irule make_ssa_order_param_ptr_ok >> simp[]) >>
      qpat_assum `!u. execution_frame t = execution_frame u ==> _`
        (qspec_then `s` mp_tac) >>
      asm_simp_tac bool_ss []) >>
  drule_all make_ssa_order_cut_align_while >>
  disch_then (qx_choosel_then [`u`,`G0`,`tn0`,`rest`] strip_assume_tac) >>
  `active_inst fn i' u` by
    metis_tac[frame_reachable_while_unrestricted, scfg_frame_reachable_active] >>
  qexistsl_tac [`stk`,`G0`,`tn0`,`fn`,`i'`,`u`] >>
  `execution_frame t = execution_frame u` by metis_tac[make_ssa_order_cut_control] >>
  rpt conj_tac
  >- fs[Abbr `Q`]
  >- first_assum ACCEPT_TAC >>
  disch_then (map_every assume_tac o CONJUNCTS) >> conj_tac
  >- (qpat_x_assum `ptr_state_ok _ _ _ _ _ _ \/ _` strip_assume_tac
      >- (disj1_tac >>
          `!p x. MEM p rest /\ MEM x p.inst_outputs ==> ~MEM (Var x) i'.inst_operands` by
            metis_tac[] >>
          drule_all make_ssa_order_cut_ptr_ok >> metis_tac[]) >>
      disj2_tac >> metis_tac[make_ssa_order_decode_stop]) >>
  qpat_assum `!v. execution_frame t = execution_frame v ==> _`
    (qspec_then `u` mp_tac) >>
  asm_simp_tac bool_ss []
QED
