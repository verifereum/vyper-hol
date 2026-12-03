Theory functionInlinerSiteRun
Ancestors
  functionInlinerSiteRel functionInlinerSiteStep o1LowerDloadRangeTransport
  o1LowerDloadRelocationKernel o1PassContract functionInlinerSiteInv
  o1ContractSimplifyCfgSrcFrame lowerDloadConfiguredOrigins contextCodegenRel
  ptrDiscipline list rich_list venomExecSemantics venomState venomInst words

Theorem inl_read_memory:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  (!j. j < z ==> inl_memory_demand sites dyn lo mask (p+j) (q+j)) ==>
  read_memory p z s = read_memory q z t
Proof
  strip_tac >>
  irule read_memory_eq_from_bytes >> rpt strip_tac >>
  fs[inl_site_memory_agree_def, inl_memory_demand_def, ld_memory_agree_def] >>
  res_tac >> gvs[] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_revert_step:
  inl_site_memory_agree sites dyn lo mask s.vs_memory t.vs_memory /\
  i.inst_opcode = REVERT /\ i.inst_operands = [p_op;z_op] /\
  j.inst_opcode = REVERT /\ j.inst_operands = [q_op;z_op'] /\
  eval_operand p_op s = SOME p /\ eval_operand q_op t = SOME q /\
  eval_operand z_op s = SOME z /\ eval_operand z_op' t = SOME z /\
  (!k. k < w2n z ==>
     inl_memory_demand sites dyn lo mask (w2n p+k) (w2n q+k)) ==>
  ?s' t'. step_inst_base i s = Abort Revert_abort s' /\
           step_inst_base j t = Abort Revert_abort t' /\
           dead_result_rel D (Abort Revert_abort s') (Abort Revert_abort t') /\
           s'.vs_returndata = t'.vs_returndata
Proof
  strip_tac >>
  `read_memory (w2n p) (w2n z) s = read_memory (w2n q) (w2n z) t` by
    (irule inl_read_memory >> metis_tac[]) >>
  qexistsl_tac [`revert_state (set_returndata (read_memory (w2n p) (w2n z) s) s)`,
                `revert_state (set_returndata (read_memory (w2n q) (w2n z) t) t)`] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  conj_tac >- fs[step_inst_base_opcode_eqs, read_memory_def] >>
  simp[dead_result_rel_def, revert_state_def, set_returndata_def]
QED

Theorem inl_revert_forward_suffix:
  rfp_cut_safe_at fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb i j /\
  (s.vs_inst_idx = i \/ s.vs_inst_idx = j) /\ n <= i ==>
  revert_forward_pair
    (bb with bb_instructions := DROP n bb.bb_instructions) (i-n) (j-n)
Proof
  strip_tac >>
  `revert_forward_pair (bb with bb_instructions := DROP i bb.bb_instructions)
    0 (j-i)` by metis_tac[rfp_cut_safe_at_def] >>
  `i < LENGTH bb.bb_instructions /\ i < j` by
    (qpat_assum `revert_forward_pair bb i j`
       (mp_tac o MATCH_MP revert_forward_pair_split) >>
     strip_tac >> simp[] >> decide_tac) >>
  qabbrev_tac `pre = TAKE (i-n) (DROP n bb.bb_instructions)` >>
  `LENGTH pre = i-n` by
    (simp[Abbr`pre`, LENGTH_TAKE_EQ] >> decide_tac) >>
  `pre ++ DROP i bb.bb_instructions = DROP n bb.bb_instructions` by
    (`DROP (i-n) (DROP n bb.bb_instructions) = DROP i bb.bb_instructions` by
       (simp[DROP_DROP_T] >> `i-n+n = i` by decide_tac >> simp[]) >>
     metis_tac[TAKE_DROP]) >>
  qpat_assum `revert_forward_pair (_ with bb_instructions := DROP i _) 0 _`
    (mp_tac o MATCH_MP (Q.SPEC `pre` scfg_revert_forward_pair_prefix)) >>
  `i-n + (j-i) = j-n` by decide_tac >>
  simp[]
QED
