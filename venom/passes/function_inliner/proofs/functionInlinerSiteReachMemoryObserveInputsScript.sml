Theory functionInlinerSiteReachMemoryObserveInputs
Ancestors
  functionInlinerSiteReachMemoryStep functionInlinerSiteReachSync
  functionInlinerSiteRun functionInlinerSiteRel
  lowerDloadPtrLog lowerDloadSafetyHashLog lowerDloadSafetyValues
  contextCodegenRelProps contextCodegenRel memLocDefs ptrDiscipline
  venomOperandProps venomExecSemantics venomState venomWf venomInst
  fnFrameBoundaryInvoke list rich_list words arithmetic pred_set

(* Reading a clean range uses the boundary's actual byte agreement, not
   just the unmasked pairing used to transport memory taint. *)
Theorem observe_read_agree[local]:
  MEM i.inst_opcode [SHA3; LOG] /\ inst_wf i /\ taint_ok (fn:ir_function) tn i s /\
  inl_site_memory_agree sites dyn lo tn.t_mem s.vs_memory t.vs_memory /\
  MEM a i.inst_operands /\ mem_read_ops i = SOME io /\
  io.iao_ofst = a /\ io.iao_max_size = SOME b /\
  eval_operands i.inst_operands s = SOME vals /\
  eval_operand a s = SOME p /\ eval_operand b s = SOME n /\
  (op_taint tn a = {} /\ MEM (w2n p,w2n n) (source_memory_read_ranges i s) ==>
   !k m. k < w2n n /\ w2n p + k NOTIN m ==>
     inl_memory_demand sites dyn lo m (w2n p+k) (w2n q+k)) ==>
  read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `MEM (w2n p,w2n n) (source_memory_read_ranges i s)` by
    metis_tac[source_memory_access_ranges] >>
  `op_taint tn a = {}` by
    (drule taint_ok_observation_operand >> fs[MEM]) >>
  irule inl_read_memory >>
  rpt (goal_assum (drule_at Any)) >> rpt strip_tac >>
  `w2n p + j NOTIN tn.t_mem` by
    (qpat_assum `taint_ok _ _ _ _`
       (qspecl_then [`w2n p`, `w2n n`, `w2n p + j`] mp_tac o
        CONJUNCT2 o REWRITE_RULE[taint_ok_def]) >>
     `w2n p <= w2n p + j /\ w2n p + j < w2n p + w2n n` by decide_tac >>
     qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE[MEM]) >>
     simp[]) >>
  first_x_assum irule >> simp[]
QED

Theorem observe_topics_agree[local]:
  !ops topics.
    eval_operands (MAP M ops) t = SOME topics /\
    (!a y. MEM a ops /\ eval_operand (M a) t = SOME y ==>
           eval_operand a s = SOME y) ==>
    eval_operands ops s = SOME topics
Proof
  Induct >> simp[eval_operands_def, AllCaseEqs()] >> metis_tac[]
QED

Theorem observe_log_scalar_position[local]:
  MEM c pre /\ FILTER ($= c) (pre ++ [a]) = [c] ==> a <> c
Proof
  strip_tac >> CCONTR_TAC >> gvs[FILTER_APPEND] >>
  Cases_on `FILTER ($= c) pre` >> gvs[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[]
QED

Theorem inl_reach_memory_inputs_observed:
  MEM s.rc_inst.inst_opcode [SHA3;LOG] /\ inst_wf s.rc_inst /\
    t.rc_inst.inst_opcode = s.rc_inst.inst_opcode /\ t.rc_inst.inst_operands = MAP (inl_map_operand w.rw_frame.if_var) s.rc_inst.inst_operands /\
    taint_ok s.rc_fn s.rc_taint s.rc_inst s.rc_state /\
    (!a y. MEM a s.rc_inst.inst_operands /\ eval_operand ((inl_map_operand w.rw_frame.if_var) a) t.rc_state = SOME y ==>
           ?x. eval_operand a s.rc_state = SOME x) /\
    (!a y. MEM a s.rc_inst.inst_operands /\ eval_operand ((inl_map_operand w.rw_frame.if_var) a) t.rc_state = SOME y /\
      (MEM s.rc_inst.inst_opcode [ILOAD;ISTORE] \/
       (FILTER ($= a) s.rc_inst.inst_operands = [a] ==>
        !io. mem_read_ops s.rc_inst = SOME io \/ mem_write_ops s.rc_inst = SOME io ==>
             io.iao_ofst <> a)) ==>
      (?x. eval_operand a s.rc_state = SOME x /\ word_agree_except (op_taint s.rc_taint a) x y) /\
      op_prov s.rc_prov a = NONE) /\
    (!writing io x y len.
      (if writing then mem_write_ops s.rc_inst else mem_read_ops s.rc_inst) = SOME io /\
      eval_operand io.iao_ofst s.rc_state = SOME x /\
      eval_operand ((inl_map_operand w.rw_frame.if_var) io.iao_ofst) t.rc_state = SOME y /\ op_taint s.rc_taint io.iao_ofst = {} /\
      MEM (w2n x,len)
        ((if writing then source_memory_write_ranges else source_memory_read_ranges) s.rc_inst s.rc_state) ==>
      (len <> 0 /\ op_prov s.rc_prov io.iao_ofst = NONE ==> w2n x + len <= lo) /\
      !k m. k < len /\ w2n x+k NOTIN m ==> (inl_memory_demand w.rw_sites w.rw_dyn lo) m (w2n x+k) (w2n y+k)) /\
    inl_site_memory_agree w.rw_sites w.rw_dyn lo s.rc_taint.t_mem s.rc_state.vs_memory t.rc_state.vs_memory /\
    step_inst fuel C' t.rc_inst t.rc_state = OK tp ==>
    inl_reach_memory_inputs ((inl_memory_demand w.rw_sites w.rw_dyn lo) {}) s.rc_taint s.rc_inst s.rc_state t.rc_inst t.rc_state
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM ORELSEC BETA_CONV)) >>
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  qabbrev_tac `i = s.rc_inst` >> qabbrev_tac `j = t.rc_inst` >>
  qabbrev_tac `ss = s.rc_state` >> qabbrev_tac `ts = t.rc_state` >>
  qabbrev_tac `tn = s.rc_taint` >>
  qabbrev_tac `M = inl_map_operand w.rw_frame.if_var` >>
  `!a. MEM a i.inst_operands ==> op_taint tn a = {}` by
    (rpt strip_tac >> drule taint_ok_observation_operand >> fs[MEM]) >>
  `!a y. MEM a i.inst_operands /\ eval_operand (M a) ts = SOME y /\
     (FILTER ($= a) i.inst_operands = [a] ==>
      !io. mem_read_ops i = SOME io \/ mem_write_ops i = SOME io ==>
           io.iao_ofst <> a) ==> eval_operand a ss = SOME y` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     qpat_x_assum `!a y. _ ==> _ /\ op_prov _ _ = NONE`
       (qspecl_then [`a`, `y`] mp_tac) >>
     (impl_tac >- (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
                                         disj2_tac >> first_assum ACCEPT_TAC])) >>
     simp[ld_word_agree_empty]) >>
  `!a b io p q n vals.
     mem_read_ops i = SOME io /\ io.iao_ofst = a /\ io.iao_max_size = SOME b /\
     MEM a i.inst_operands /\ eval_operands i.inst_operands ss = SOME vals /\
     eval_operand a ss = SOME p /\ eval_operand (M a) ts = SOME q /\
     eval_operand b ss = SOME n ==>
     read_memory (w2n p) (w2n n) ss = read_memory (w2n q) (w2n n) ts` by
    (rpt gen_tac >> disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
     irule observe_read_agree >>
     rpt (goal_assum (drule_at Any)) >>
     simp[] >> strip_tac >>
     qpat_x_assum `!writing io x y len. _`
       (qspec_then `F` (drule_at (Pat `MEM _ (source_memory_read_ranges _ _)`) o
                        REWRITE_RULE[COND_CLAUSES])) >>
     disch_then (qspecl_then [`io`, `q`] mp_tac) >> simp[]) >>
  qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac
  >- suspend "sha3"
  >> suspend "log"
QED

Resume inl_reach_memory_inputs_observed[sha3]:
  `?a b v. i.inst_operands = [a;b] /\ i.inst_outputs = [v]` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  `j.inst_opcode = SHA3` by simp[] >>
  `step_inst_base j ts = OK tp` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >> simp[step_inst_non_invoke]) >>
  `?q n. eval_operand (M a) ts = SOME q /\ eval_operand (M b) ts = SOME n` by
    (drule_all ld_sha3_target_shape >> simp[]) >>
  `?p. eval_operand a ss = SOME p` by metis_tac[MEM] >>
  `eval_operand b ss = SOME n` by
    (qpat_assum `!a y. _ ==> eval_operand a ss = SOME y`
       (qspecl_then [`b`, `n`] mp_tac) >>
     Cases_on `a = b` >> simp[mem_read_ops_def, mem_write_ops_def]) >>
  `mem_read_ops i = SOME <|iao_ofst := a; iao_size := SOME b; iao_max_size := SOME b|>` by
    simp[mem_read_ops_def] >>
  `eval_operands i.inst_operands ss = SOME [p;n]` by simp[eval_operands_def] >>
  `read_memory (w2n p) (w2n n) ss = read_memory (w2n q) (w2n n) ts` by
    (qpat_assum `!a b io p q n vals. _ ==> _` irule >>
     rpt (goal_assum (drule_at Any)) >> simp[]) >>
  simp[inl_reach_memory_inputs_def, eval_operands_def]
QED

Resume inl_reach_memory_inputs_observed[log]:
  `?tc rest. i.inst_operands = Lit tc :: rest /\
              LENGTH rest = w2n tc + 2 /\ i.inst_outputs = []` by
    (qpat_x_assum `inst_wf i` mp_tac >> simp[inst_wf_def]) >>
  `?a b ops. rest = ops ++ [b;a] /\ LENGTH ops = w2n tc` by
    (drule log_tail_layout >> simp[REVERSE_APPEND] >> metis_tac[LENGTH_REVERSE]) >>
  `i.inst_operands = Lit tc :: REVERSE (a::b::REVERSE ops)` by
    simp[REVERSE_APPEND] >>
  drule_all log_read_ops >> strip_tac >>
  `j.inst_opcode = LOG` by simp[] >>
  `j.inst_operands = Lit tc :: (MAP M ops ++ [M b; M a])` by
    simp[Abbr `M`, inl_map_operand_def] >>
  `?q n topics.
      eval_operand (M a) ts = SOME q /\ eval_operand (M b) ts = SOME n /\
      eval_operands (MAP M ops) ts = SOME topics` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[step_inst_non_invoke] >>
     pure_once_rewrite_tac[step_inst_base_def] >>
     asm_rewrite_tac[opcode_case_def] >>
     simp[REVERSE_APPEND, LET_THM, eval_operands_reverse, AllCaseEqs()] >>
     metis_tac[]) >>
  `!c y. MEM c (ops ++ [b]) /\ eval_operand (M c) ts = SOME y ==>
         eval_operand c ss = SOME y` by
    (rpt gen_tac >> strip_tac >>
     qpat_assum `!a y. _ ==> eval_operand a ss = SOME y`
       (qspecl_then [`c`, `y`] mp_tac) >>
     (impl_tac >-
       (rpt conj_tac >- fs[REVERSE_APPEND] >- simp[] >>
        disch_tac >> `a <> c` suffices_by simp[] >>
        irule observe_log_scalar_position >>
        qexists `Lit tc :: (ops ++ [b])` >>
        qpat_x_assum `FILTER ($= c) i.inst_operands = [c]` mp_tac >>
        fs[REVERSE_APPEND, GSYM listTheory.APPEND_ASSOC])) >> simp[]) >>
  `?p. eval_operand a ss = SOME p` by
    (qpat_assum `!a y. _ ==> ?x. eval_operand a ss = SOME x`
       (qspecl_then [`a`, `q`] mp_tac) >> simp[REVERSE_APPEND]) >>
  `eval_operand b ss = SOME n` by fs[] >>
  `eval_operands ops ss = SOME topics` by
    (irule observe_topics_agree >>
     rpt (goal_assum (drule_at Any)) >> fs[]) >>
  `eval_operands rest ss = SOME (topics ++ [n;p])` by
    simp[eval_operands_append, eval_operands_def] >>
  `eval_operands i.inst_operands ss = SOME (tc :: (topics ++ [n;p]))` by
    simp[REVERSE_APPEND, eval_operands_append, eval_operands_def, eval_operand_def] >>
  `read_memory (w2n p) (w2n n) ss = read_memory (w2n q) (w2n n) ts` by
    (qpat_assum `!a b io p q n vals. _ ==> _` irule >>
     rpt (goal_assum (drule_at Any)) >> simp[REVERSE_APPEND]) >>
  `LENGTH topics = w2n tc` by metis_tac[eval_operands_some_length] >>
  simp[inl_reach_memory_inputs_def, REVERSE_APPEND] >>
  qexistsl [`topics`, `p`, `q`, `n`] >>
  simp[eval_operands_append, eval_operands_def]
QED

Finalise inl_reach_memory_inputs_observed
