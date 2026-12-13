Theory scratchO2DftTerminator
Ancestors
  dftGasInvExtraction dftGasInvFlexibleTrace dftGasInvPrefixRun
  dftRunRel dftScheduleOrder dftWf venomWf venomInst venomState list sorting

Theorem scratch_dft_djmp_selector_agreement:
  dft_fn_rel sf tf /\ MEM bb sf.fn_blocks /\
  lookup_block name sf.fn_blocks = SOME bb /\
  lookup_block name tf.fn_blocks = SOME bt /\
  bb.bb_instructions = ps ++ (pre ++ [inst]) /\
  bt.bb_instructions = ps ++ (scheduled ++ [inst]) /\
  EVERY (\i. is_pseudo i.inst_opcode) ps /\
  EVERY (\i. ~is_pseudo i.inst_opcode) (pre ++ [inst]) /\
  inst.inst_opcode = DJMP /\ inst.inst_operands = sel::ops /\
  s0.vs_inst_idx = LENGTH ps /\
  inv_ev_ftrace orc p d C pre s0 u /\
  inv_ev_ftrace orc p d C scheduled s0 v ==>
  eval_operand sel u = eval_operand sel v /\ u.vs_labels = v.vs_labels
Proof
  strip_tac >>
  `dft_block_rel bb bt` by metis_tac[dft_fn_rel_lookup_order] >>
  `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = ps /\
    FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = pre ++ [inst]` by
    (`FILTER (\i. is_pseudo i.inst_opcode) ps = ps /\
      FILTER (\i. ~is_pseudo i.inst_opcode) ps = [] /\
      FILTER (\i. is_pseudo i.inst_opcode) (pre ++ [inst]) = [] /\
      FILTER (\i. ~is_pseudo i.inst_opcode) (pre ++ [inst]) = pre ++ [inst]` by
       (simp[FILTER_EQ_ID, FILTER_EQ_NIL, EVERY_MEM] >> fs[EVERY_MEM]) >>
     asm_rewrite_tac[FILTER_APPEND_DISTRIB, APPEND_NIL, APPEND]) >>
  `PERM (MAP (\i. i.inst_id) (scheduled ++ [inst]))
        (MAP (\i. i.inst_id) (pre ++ [inst])) /\
    EVERY (from_block bb.bb_instructions) scheduled` by
    (qpat_assum `dft_block_rel bb bt`
       (CONJUNCTS_THEN2 (K ALL_TAC) (qx_choose_then `row_body` strip_assume_tac) o
        REWRITE_RULE [dft_block_rel_def]) >>
     `row_body = scheduled ++ [inst]` by
       (qpat_assum `bt.bb_instructions = FILTER _ _ ++ row_body` (fn row_eq =>
        qpat_assum `bt.bb_instructions = ps ++ (scheduled ++ [inst])` (fn cursor_eq =>
        qpat_assum `FILTER (\i. is_pseudo i.inst_opcode) bb.bb_instructions = ps`
          (fn filter_eq =>
            ACCEPT_TAC (REWRITE_RULE [filter_eq, APPEND_11] (TRANS (SYM row_eq) cursor_eq)))))) >>
     qpat_assum `FILTER (\i. ~is_pseudo i.inst_opcode) bb.bb_instructions = pre ++ [inst]`
       (fn filter_eq => fs[filter_eq, EVERY_APPEND])) >>
  drule_all inv_ftrace_original_representatives >> strip_tac >>
  rename1 `inv_ev_ftrace orc p d C consumed s0 v` >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[dft_fn_rel_def, wf_fn_block_inst_ids_distinct] >>
  `ALL_DISTINCT (pre ++ [inst])` by
    (`ALL_DISTINCT (MAP (\i. i.inst_id) pre ++ [inst.inst_id])` by
       (qpat_assum `ALL_DISTINCT (MAP _ bb.bb_instructions)` mp_tac >>
        qpat_assum `bb.bb_instructions = _`
          (fn th => PURE_REWRITE_TAC [th, MAP_APPEND, ALL_DISTINCT_APPEND]) >>
        simp[]) >>
     `ALL_DISTINCT (MAP (\i. i.inst_id) (pre ++ [inst]))` by simp[MAP_APPEND] >>
     drule_then ACCEPT_TAC ALL_DISTINCT_MAP) >>
  `PERM (consumed ++ [inst]) (pre ++ [inst])` by
    (irule inv_original_ids_perm >> conj_tac
     >- (qexists_tac `bb.bb_instructions` >> simp[EVERY_MEM, MEM_APPEND] >>
         qx_gen_tac `i` >> strip_tac >>
         qpat_assum `EVERY _ consumed`
           (qspec_then `i` mp_tac o REWRITE_RULE [EVERY_MEM]) >>
         fs[MEM_APPEND]) >>
     qpat_assum `MAP _ consumed = MAP _ scheduled` (fn th => fs[MAP_APPEND, th])) >>
  `PERM consumed pre` by
    (qpat_assum `PERM (consumed ++ [inst]) _`
       (ACCEPT_TAC o PURE_REWRITE_RULE [CONJUNCT2 PERM_APPEND_IFF])) >>
  `FILTER (\i. ~MEM i consumed) pre = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[PERM_MEM_EQ]) >>
  `inv_ev_ftrace orc p d C pre s0 v` by
    (irule (SRULE [] (Q.INST [`srcpost` |-> `[]`, `later` |-> `[]`]
       inv_lookup_completed_sort)) >>
     simp[MAP_APPEND] >> conj_tac >- fs[EVERY_APPEND] >>
     qexistsl_tac [`bb`, `bt`, `consumed`, `sf`, `tf`, `name`, `inst`, `ps`] >>
     fs[MAP_APPEND, APPEND_ASSOC, EVERY_APPEND]) >>
  `!t. inv_ev_ftrace orc p d C pre s0 t <=>
        inv_ev_prefix orc p d C bb (LENGTH pre) s0 t` by
    (gen_tac >> irule inv_ev_ftrace_slice >>
     qexistsl_tac [`ps`, `[inst]`] >> simp[]) >>
  `u = v` by metis_tac[inv_ev_prefix_unique] >> simp[]
QED
