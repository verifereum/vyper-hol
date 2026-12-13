Theory createWindowLocalReads
Ancestors
  createWindowTrial bodyPtrDefs loweringStateRelDefs unitMemInv fragExecMem
  unitTransformDefs codegenRel contextCodegenRel memLocDefs ptrDiscipline
  compileEnv vyperState venomState venomInst venomEffects words finite_map
  memoryValueDefs valueEncodingDefs vyperAST vyperTyping vyperValue arithmetic
  pred_set

Theorem create_window_covered_word:
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [Var p] /\
  ptr_covers G tn p w 32 /\ lookup_var p w = SOME addr /\
  w2n addr + 32 <= w.vs_alloca_next /\
  w.vs_alloca_next < dimword (:256) /\ w2n w.vs_initial_fmp <= w2n w.vs_fmp ==>
  raw_mem_ok ctx func inst w /\ ptr_state_ok lo G tn func inst w
Proof
  strip_tac >>
  gvs[ptr_covers_def, raw_mem_ok_def, ptr_state_ok_def,
      inst_mem_ok_in_fn_def, inst_mem_below_frontiers_def, dalloca_no_wrap_def,
      access_ok_def, taint_ok_def, source_memory_read_ranges_def,
      source_memory_write_ranges_def, mem_read_ops_def, eval_operand_def] >>
  metis_tac[]
QED

Theorem create_window_storage_assignment_header:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME create /\ create.inst_opcode = CREATE /\
  get_instruction bb (SUC s.vs_inst_idx) = SOME store /\
  store.inst_opcode = SSTORE /\ store.inst_outputs = [] /\
  get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME load /\
  load.inst_opcode = MLOAD /\ load.inst_operands = [Var p] /\
  p NOTIN set create.inst_outputs /\
  cont (DRESTRICT G0 (COMPL (set create.inst_outputs)))
    (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set create.inst_outputs)))
    func (s with vs_inst_idx := SUC s.vs_inst_idx) ==>
  ?tv tr tw G tn w.
    create_window cont func PG s G0 tn0 tv tr tw G tn w /\
    w = s with vs_inst_idx := SUC (SUC s.vs_inst_idx) /\
    ~window_dependent tv tr tw load /\
    FLOOKUP G p = FLOOKUP G0 p /\ op_taint tn (Var p) = op_taint tn0 (Var p)
Proof
  strip_tac >>
  qexistsl_tac
    [`set create.inst_outputs`, `all_effects`,
     `all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}`,
     `DRESTRICT G0 (COMPL (set create.inst_outputs))`,
     `tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set create.inst_outputs))`,
     `s with vs_inst_idx := SUC (SUC s.vs_inst_idx)`] >>
  simp[op_taint_def, FLOOKUP_DRESTRICT, IN_COMPL] >>
  conj_tac
  >- (qpat_x_assum `load.inst_opcode = MLOAD` kall_tac >>
      mp_tac (cj 2 create_window_rules) >>
      disch_then (qspecl_then
        [`cont`, `func`, `PG`, `s`, `G0`, `tn0`, `set create.inst_outputs`,
         `all_effects`, `all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}`,
         `DRESTRICT G0 (COMPL (set create.inst_outputs))`,
         `tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set create.inst_outputs))`,
         `s with vs_inst_idx := SUC s.vs_inst_idx`, `bb`, `store`] mp_tac) >>
      simp[window_dependent_def, window_write_effects_def,
           read_effects_def, write_effects_def, all_effects_def, empty_effects_def,
           is_pseudo_def, is_terminator_def, DISJOINT_DEF, EXTENSION,
           INSERT_UNION, INSERT_COMM] >>
      strip_tac >> first_x_assum irule >>
      mp_tac (cj 1 create_window_rules) >>
      disch_then (qspecl_then [`cont`,`func`,`PG`,`s`,`G0`,`tn0`,`bb`,`create`] mp_tac) >>
      simp[window_write_effects_def, read_effects_def, all_effects_def,
           INSERT_COMM]) >>
  simp[window_dependent_def, window_write_effects_def, inst_uses_def,
       operand_vars_def, operand_var_def, read_effects_def, write_effects_def, empty_effects_def,
       DISJOINT_DEF, EXTENSION]
QED

Theorem create_window_storage_assign_first_local_read:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME create /\ create.inst_opcode = CREATE /\
  get_instruction bb (SUC s.vs_inst_idx) = SOME store /\
  store.inst_opcode = SSTORE /\ store.inst_outputs = [] /\
  get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME load /\
  load.inst_opcode = MLOAD /\ load.inst_operands = [Var p] /\
  p NOTIN set create.inst_outputs /\
  local_ptrs_rel func cenv es.scopes s /\ ghost_inv_at D lo d cenv cx es G0 tn0 s /\
  lookup_scopes name es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) cap) /\ 32 <= cap /\
  s.vs_alloca_next < dimword (:256) /\ w2n s.vs_initial_fmp <= w2n s.vs_fmp ==>
  ?tv tr tw G tn w.
    create_window (\g t f st. ~decode_stop g t f st)
      func PG s G0 tn0 tv tr tw G tn w /\
    get_instruction bb w.vs_inst_idx = SOME load /\
    ~window_dependent tv tr tw load /\
    raw_mem_ok ctx func load w /\ ptr_state_ok lo G tn func load w
Proof
  strip_tac >>
  `!g t. ~decode_stop g t func (s with vs_inst_idx := SUC s.vs_inst_idx)` by
    (rpt strip_tac >>
     drule_all (SIMP_RULE (srw_ss()) [] (Q.INST
       [`s` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`]
       (SPEC_ALL decode_stop_head_opcode))) >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  mp_tac (Q.INST [`cont` |-> `\g t f st. ~decode_stop g t f st`]
    (SPEC_ALL create_window_storage_assignment_header)) >>
  simp[] >> strip_tac >>
  qexistsl_tac [`tv`,`tr`,`tw`,`G`,`tn`,
                `s with vs_inst_idx := SUC (SUC s.vs_inst_idx)`] >>
  simp[] >>
  fs[local_ptrs_rel_def, ghost_inv_at_def] >>
  res_tac >>
  irule create_window_covered_word >>
  fs[ptr_covers_def, lookup_var_def] >>
  first_assum (irule_at Any) >> decide_tac
QED

Theorem create_window_array_element_address:
  val_wf (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs)) /\
  memory_value_rel (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs))
    (w2n srcAddr) s.vs_memory /\
  w2n idx < w2n (mem_word_at (w2n srcAddr) s.vs_memory) /\
  w2n srcAddr + 32 + 32 * n <= limit /\ limit < dimword (:256) ==>
  w2n (srcAddr + 32w + idx * 32w : 256 word) = w2n srcAddr + 32 + 32 * w2n idx /\
  w2n idx < n
Proof
  strip_tac >>
  fs[memory_value_rel_def, val_wf_def] >>
  `LENGTH xs < dimword (:256)` by decide_tac >>
  `w2n idx < LENGTH xs` by
    (qpat_x_assum `w2n idx < _` mp_tac >>
     asm_rewrite_tac[] >> simp[w2n_n2w, LESS_MOD]) >>
  `w2n srcAddr + (32 + 32 * w2n idx) < dimword (:256)` by decide_tac >>
  simp[word_add_def, word_mul_def, w2n_n2w, LESS_MOD] >> decide_tac
QED

Theorem create_window_array_element_range:
  val_wf (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs)) /\
  memory_value_rel (ArrayTV et (Dynamic n)) (ArrayV (DynArrayV xs))
    (w2n srcAddr) s.vs_memory /\
  w2n idx < w2n (mem_word_at (w2n srcAddr) s.vs_memory) /\
  w2n srcAddr + 32 + 32 * n <= limit /\ limit < dimword (:256) ==>
  w2n (srcAddr + 32w + idx * 32w : 256 word) + 32 <= limit
Proof
  strip_tac >> drule_all create_window_array_element_address >> decide_tac
QED

Theorem create_window_scalar_decode_range:
  value_has_type (BaseTV (BytesT (Dynamic n))) (BytesV bs) /\
  memory_value_rel (BaseTV (BytesT (Dynamic n))) (BytesV bs)
    (w2n srcAddr) s.vs_memory /\
  mem_word_at (w2n srcAddr) s.vs_memory = 32w /\
  w2n srcAddr + 32 + n <= limit /\ limit < dimword (:256) ==>
  w2n (srcAddr + 32w : 256 word) + 32 <= limit
Proof
  strip_tac >>
  fs[memory_value_rel_def, value_has_type_def, val_in_memory_def] >>
  `LENGTH bs < dimword (:256)` by decide_tac >>
  fs[LESS_MOD] >>
  `w2n srcAddr + 32 < dimword (:256)` by decide_tac >>
  simp[word_add_def, w2n_n2w, LESS_MOD] >> decide_tac
QED

Theorem create_window_local_resources:
  local_ptrs_rel func cenv es.scopes s /\ ghost_inv_at D lo d cenv cx es G tn s /\
  lookup_scopes name es.scopes = SOME entry /\
  FLOOKUP cenv.ce_vars name = SOME (PtrVar (Var p) cap) ==>
  ?a. lookup_var p s = SOME a /\ ptr_covers G tn p s cap /\
      w2n a + cap <= s.vs_alloca_next /\ type_memory_size entry.type <= cap /\
      val_wf entry.type entry.value /\
      memory_value_rel entry.type entry.value (w2n a) s.vs_memory /\
      !m. mem_agree_outside tn.t_mem s.vs_memory m ==>
          val_in_memory entry.type entry.value (w2n a) m
Proof
  strip_tac >>
  fs[local_ptrs_rel_def, ghost_inv_at_def] >>
  res_tac >> metis_tac[]
QED
