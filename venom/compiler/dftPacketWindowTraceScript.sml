Theory dftPacketWindowTrace
Ancestors
  dftGasFromListTraceDefs dftGasFromListTraceNames dftGasOracleFromList venomExecProofs
  venomInst venomInstProofs venomState pair list rich_list arithmetic

Triviality ordered_append:
  (!m n. m < n /\ n < LENGTH xs ==> R (EL m xs) (EL n xs)) /\
  (!m n. m < n /\ n < LENGTH ys ==> R (EL m ys) (EL n ys)) /\
  (!x y. MEM x xs /\ MEM y ys ==> R x y) ==>
  !m n. m < n /\ n < LENGTH (xs ++ ys) ==>
    R (EL m (xs ++ ys)) (EL n (xs ++ ys))
Proof
  simp[LENGTH_APPEND] >> rpt strip_tac >>
  Cases_on ‘n < LENGTH xs’ >-
    (‘m < LENGTH xs’ by decide_tac >> asm_simp_tac bool_ss [EL_APPEND]) >>
  ‘n - LENGTH xs < LENGTH ys’ by decide_tac >>
  Cases_on ‘m < LENGTH xs’ >> asm_simp_tac bool_ss [EL_APPEND]
  >- metis_tac[EL_MEM] >>
  qpat_assum ‘!m n. m < n /\ n < LENGTH ys ==> _’ match_mp_tac >> decide_tac
QED

Triviality call_visits_leave_frame:
  MEM ((p,d,id),f,i,s) (trace_step p d fuel C fn inst t) ==> F
Proof
  metis_tac[trace_step_not_root, MEM_MAP, FST]
QED

Triviality call_visits_precede_other_calls:
  ~MEM inst.inst_id (MAP (λi. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions)) /\
  MEM ((q,e,id),f,i,u) (trace_step p d fuel C fn inst t) /\
  MEM ((q,e,id'),f',i',v) (trace_block p d fuel C fn bb s) ==>
  F
Proof
  strip_tac >>
  drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [block_region_def])
    trace_step_region >>
  drule_then (strip_assume_tac o SIMP_RULE (srw_ss()) [block_region_def])
    trace_block_region >>
  gvs[] >>
  metis_tac[call_visits_leave_frame, frame_not_below_self, frame_below_def,
            frame_call_site_unique]
QED

Triviality later_blocks_change_frame_or_depth:
  MEM ((q,e,id),f,i,u) (trace_block p d fuel C fn bb s) /\
  MEM ((q,e,id'),f',i',v) (trace_blocks p d fuel C fn t) ==>
  F
Proof
  strip_tac >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) []) trace_block_region >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) []) trace_blocks_region >>
  `later_region p d (q,e,id)` by fs[later_region_def] >>
  metis_tac[block_later_disjoint]
QED

val cursor_order = “λ(e,fn,i,s):list_visit (e',fn',i',t):list_visit.
  FST e = FST e' /\ FST (SND e) = FST (SND e') ==>
  fn = fn' /\ s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx < t.vs_inst_idx”;

Triviality root_visit_order:
  MEM v (trace_step p d fuel C fn inst s) \/
  (step_inst fuel C inst s = OK t /\ ~is_terminator inst.inst_opcode /\
   MEM v (trace_block p d fuel C fn bb (t with vs_inst_idx := SUC s.vs_inst_idx))) ==>
  ^cursor_order ((p,d,inst.inst_id),fn,inst,s) v
Proof
  PairCases_on ‘v’ >> simp[] >>
  strip_tac >> strip_tac >> gvs[]
  >- metis_tac[call_visits_leave_frame] >>
  drule ahead_trace_block_root >> simp[] >> strip_tac >>
  drule_all step_preserves_control_flow >> simp[]
QED

val cursor_append = Q.ISPEC ‘^cursor_order’ (GEN “R:α -> α -> bool” ordered_append);
val cursor_cons = REWRITE_RULE [APPEND]
  (Q.SPECL [‘[head]’,‘tail’] (GENL [“xs:list_visit list”, “ys:list_visit list”] cursor_append));

Theorem trace_visit_cursor_order:
  (!p d fuel C fn inst s.
    EVERY (λf. EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions))
      f.fn_blocks) C.ctx_functions ==>
    !m n. m < n /\ n < LENGTH (trace_step p d fuel C fn inst s) ==>
      ^cursor_order (EL m (trace_step p d fuel C fn inst s))
        (EL n (trace_step p d fuel C fn inst s))) /\
  (!p d fuel C fn bb s.
    EVERY (λf. EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions))
      f.fn_blocks) C.ctx_functions /\
    ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions) ==>
    !m n. m < n /\ n < LENGTH (trace_block p d fuel C fn bb s) ==>
      ^cursor_order (EL m (trace_block p d fuel C fn bb s))
        (EL n (trace_block p d fuel C fn bb s))) /\
  (!p d fuel C fn s.
    EVERY (λf. EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions))
      f.fn_blocks) C.ctx_functions /\
    EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)) fn.fn_blocks ==>
    !m n. m < n /\ n < LENGTH (trace_blocks p d fuel C fn s) ==>
      ^cursor_order (EL m (trace_blocks p d fuel C fn s))
        (EL n (trace_blocks p d fuel C fn s)))
Proof
  ho_match_mp_tac trace_defs_ind >> rpt conj_tac
  >- suspend "step"
  >- suspend "block"
  >> suspend "blocks"
QED

Resume trace_visit_cursor_order[step]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on ‘inst.inst_opcode = INVOKE’ >> simp[cj 1 trace_defs] >>
  Cases_on ‘decode_invoke inst’ >> simp[] >>
  rename1 ‘decode_invoke inst = SOME pair’ >> PairCases_on ‘pair’ >>
  Cases_on ‘lookup_function pair0 C.ctx_functions’ >> simp[] >>
  rename1 ‘lookup_function _ _ = SOME callee’ >>
  Cases_on ‘eval_operands pair1 s’ >> simp[] >>
  rename1 ‘eval_operands _ _ = SOME args’ >>
  Cases_on ‘setup_callee callee args s’ >> simp[] >>
  rename1 ‘setup_callee callee args s = SOME cs’ >>
  ‘EVERY (λbb. ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)) callee.fn_blocks’ by
    (fs[EVERY_MEM] >> metis_tac[lookup_function_MEM]) >>
  first_x_assum (qspecl_then [‘(pair0,pair1)’,‘pair0’,‘pair1’,‘callee’,‘args’,‘cs’] mp_tac) >>
  simp[]
QED

Resume trace_visit_cursor_order[block]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on ‘get_instruction bb s.vs_inst_idx’
  >- simp[Once (cj 2 trace_defs)] >>
  rename1 ‘get_instruction bb s.vs_inst_idx = SOME inst’ >>
  drule trace_block_visit >> strip_tac >>
  ‘~MEM inst.inst_id (MAP (λi. i.inst_id) (DROP (SUC s.vs_inst_idx) bb.bb_instructions))’ by
    (‘ALL_DISTINCT (MAP (λi. i.inst_id) (DROP s.vs_inst_idx bb.bb_instructions))’ by
       (rewrite_tac[MAP_DROP] >> irule ALL_DISTINCT_DROP >> simp[]) >>
     drule remaining_ids_step >> strip_tac >> fs[]) >>
  asm_rewrite_tac[] >>
  match_mp_tac cursor_cons >> conj_tac >- simp[] >> conj_tac
  >- (match_mp_tac cursor_append >> conj_tac >- metis_tac[] >>
      Cases_on ‘step_inst fuel C inst s’ >> simp[] >>
      rename1 ‘step_inst fuel C inst s = OK t’ >>
      Cases_on ‘is_terminator inst.inst_opcode’ >> simp[] >>
      qx_genl_tac [‘v’,‘w’] >> PairCases_on ‘v’ >> PairCases_on ‘w’ >>
      simp[] >>
      rpt strip_tac >> gvs[] >>
      ‘~MEM inst.inst_id (MAP (λi. i.inst_id)
         (DROP (t with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx bb.bb_instructions))’ by simp[] >>
      metis_tac[call_visits_precede_other_calls]) >>
  Cases_on ‘step_inst fuel C inst s’ >> simp[MEM_APPEND] >>
  TRY (rename1 ‘step_inst fuel C inst s = OK t’ >> Cases_on ‘is_terminator inst.inst_opcode’ >>
       simp[]) >>
  rpt strip_tac >> mp_tac (Q.INST [‘v’ |-> ‘y’] root_visit_order) >> simp[]
QED

Resume trace_visit_cursor_order[blocks]:
  rpt gen_tac >> strip_tac >> strip_tac >>
  Cases_on ‘fuel’ >- simp[] >> rename1 ‘SUC k’ >>
  Cases_on ‘lookup_block s.vs_current_bb fn.fn_blocks’
  >- simp[Once (cj 3 trace_defs)] >>
  rename1 ‘lookup_block _ _ = SOME bb’ >>
  ‘ALL_DISTINCT (MAP (λi. i.inst_id) bb.bb_instructions)’ by
    (fs[EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  Cases_on ‘eval_phis s bb.bb_instructions’ >| [
    all_tac,
    simp[Once (cj 3 trace_defs)],
    simp[Once (cj 3 trace_defs)],
    simp[Once (cj 3 trace_defs)],
    simp[Once (cj 3 trace_defs)]] >>
  rename1 ‘eval_phis _ _ = OK sp’ >>
  drule_all trace_blocks_enter >> disch_then (fn th => PURE_REWRITE_TAC [th]) >>
  match_mp_tac cursor_append >> conj_tac >- metis_tac[] >>
  Cases_on ‘exec_block k C bb
    (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)’ >> simp[] >>
  rename1 ‘exec_block _ _ _ _ = OK t’ >>
  Cases_on ‘t.vs_halted’ >> simp[] >>
  qx_genl_tac [‘v’,‘w’] >> PairCases_on ‘v’ >> PairCases_on ‘w’ >>
  simp[] >>
  rpt strip_tac >> gvs[] >> metis_tac[later_blocks_change_frame_or_depth]
QED

Finalise trace_visit_cursor_order
