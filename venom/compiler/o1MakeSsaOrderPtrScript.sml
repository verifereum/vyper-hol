Theory o1MakeSsaOrderPtr
Ancestors
  makeSsaOrderCuts makeSsaOrderFrame makeSsaOrderRf makeSsaOrderCtx
  ptrDiscipline decodeStopReach lowerDloadDescriptorObservation o1FrameLockstep
  contextCodegenRel codegenRel decodeAbortDefs passSharedProps
  venomInst venomWf venomState stateFrame finite_map list

Theorem make_ssa_order_param_no_stop:
  active_inst fn i s /\ is_param_opcode i.inst_opcode ==> ~decode_stop G tn fn s
Proof
  strip_tac >> strip_tac >>
  qpat_x_assum `active_inst _ _ _`
    (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[decode_stop_def] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[get_instruction_def] >>
  drule_all decode_stop_head_opcode >>
  fs[is_param_opcode_iff, pure_decode_opcode_def, operand_only_opcode_def]
QED

Theorem make_ssa_order_param_ptr_ok:
  is_param_opcode i.inst_opcode /\ inst_wf i ==> ptr_state_ok lo G tn fn i s
Proof
  strip_tac >> drule_all make_ssa_order_param_shape >> strip_tac >>
  fs[is_param_opcode_iff, ptr_state_ok_def, access_ok_def, taint_ok_def,
      source_memory_read_ranges_def, source_memory_write_ranges_def, op_taint_def]
QED

Theorem make_ssa_order_cut_ptr_ok:
  wf_function fn /\ make_ssa_order_cut fn s t ps /\
  active_inst fn i s /\ active_inst (ordered_fn fn) i t /\
  (!p x. MEM p ps /\ MEM x p.inst_outputs ==> ~MEM (Var x) i.inst_operands) /\
  ptr_state_ok lo G tn fn i s ==>
  ptr_state_ok lo (make_ssa_param_provenance ps PG G) (make_ssa_param_taint ps tn)
    (ordered_fn fn) i t
Proof
  strip_tac >>
  mp_tac (Q.INST [`PG` |-> `PG`, `G` |-> `G`, `tn` |-> `tn`, `i` |-> `i`]
    make_ssa_order_cut_pair) >>
  (impl_tac >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> first_assum ACCEPT_TAC)) >>
  strip_tac >>
  qabbrev_tac `G' = make_ssa_param_provenance ps PG G` >>
  qabbrev_tac `tn' = make_ssa_param_taint ps tn` >>
  qabbrev_tac `sg = FUN_FMAP I (set (operand_vars i.inst_operands))` >>
  `vars_ghost_rel sg G tn.t_var G' tn'.t_var /\ tn'.t_mem = tn.t_mem` by fs[ghost_rel_def] >>
  drule_all inst_pair_ops >>
  disch_then assume_tac >>
  `t.vs_call_entry_fmp = s.vs_call_entry_fmp` by
    metis_tac[state_rel_def, execution_frame_fields] >>
  `source_memory_write_ranges i t = source_memory_write_ranges i s /\
   source_memory_read_ranges i t = source_memory_read_ranges i s` by
    metis_tac[write_ranges_pair, read_ranges_pair] >>
  drule_all inst_pair_ops_ghost >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  `!op. MEM op i.inst_operands ==>
        eval_operand op t = eval_operand op s /\
        op_taint tn' op = op_taint tn op /\ op_prov G' op = op_prov G op` by
    (simp[MEM_EL] >> metis_tac[]) >>
  `!v. MEM (Var v) i.inst_operands ==>
       FLOOKUP G' v = FLOOKUP G v /\ (v IN FDOM G' <=> v IN FDOM G)` by
    (rpt strip_tac >> res_tac >> fs[op_prov_def] >>
     metis_tac[FLOOKUP_DEF, optionTheory.NOT_NONE_SOME]) >>
  `!ops. mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops ==>
    op_prov G' ops.iao_ofst = op_prov G ops.iao_ofst /\
    !v. ops.iao_ofst = Var v ==> FLOOKUP G' v = FLOOKUP G v` by
    (rpt gen_tac >> disch_tac >> drule ld_descriptor_offset_operand >> strip_tac >> metis_tac[]) >>
  fs[ptr_state_ok_def] >>
  conj_tac
  >- (qpat_x_assum `access_ok lo G fn i s` mp_tac >>
      simp[access_ok_def] >> strip_tac >> conj_tac
      >- (disch_tac >>
          `~in_revert_forward fn s` by metis_tac[make_ssa_order_revert_forward] >>
          qpat_x_assum `~in_revert_forward fn s ==> _` (drule_then strip_assume_tac) >>
          conj_tac
          >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
              qpat_assum `!off len. MEM (off,len) (source_memory_write_ranges i s) /\ _ ==> _`
                (qspecl_then [`off`,`len`] mp_tac) >>
              impl_tac >- metis_tac[] >>
              strip_tac >> qexistsl_tac [`ops`,`v`,`b`,`sz`] >> metis_tac[]) >>
          (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
              qpat_assum `!off len. MEM (off,len) (source_memory_read_ranges i s) /\ _ ==> _`
                (qspecl_then [`off`,`len`] mp_tac) >>
              impl_tac >- metis_tac[] >>
              strip_tac >> qexistsl_tac [`ops`,`v`,`b`,`sz`] >> metis_tac[])) >>
      rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
      `MEM (Var u) i.inst_operands /\ MEM (Var w) i.inst_operands` by simp[] >>
      qpat_assum `!u w. _ ==> ?b sz x y. _` (qspecl_then [`u`,`w`] mp_tac) >>
      impl_tac >- metis_tac[] >>
      strip_tac >> qexistsl_tac [`b`,`sz`,`x`,`y`] >> metis_tac[]) >>
  qpat_x_assum `taint_ok fn tn i s` mp_tac >>
  simp[taint_ok_def] >> strip_tac >> conj_tac
  >- (gen_tac >> strip_tac >>
      qpat_assum `!op. MEM op i.inst_operands /\ op_taint tn op <> {} ==> _`
        (qspec_then `op` mp_tac) >>
      impl_tac >- metis_tac[] >>
      strip_tac >> fs[] >> metis_tac[MEM]) >>
  first_assum ACCEPT_TAC
QED
