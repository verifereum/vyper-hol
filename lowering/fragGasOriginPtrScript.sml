(* One path carries GAS provenance, memory checks and pointer ghosts. *)
Theory fragGasOriginPtr
Ancestors
  fragGasOrigin fragGasPathPtr fragGasFocus fragGasPath decodeStopReach decodeAbortBlock
  ptrSafeRun ptrDiscipline
  gasCount gasEvents gasOracleReplay venomExecProofs fragExec
  venomExecSemantics venomInst venomState finite_map list arithmetic

Definition gas_origin_ptr_edge_def:
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
      (s, G, tn) marks (r, G', tn') <=>
    gas_origin_edge T explicit ctx func s marks r /\
    gas_path_ptr_edge retaint D lo ctx func PG G tn s
      (LENGTH marks) G' tn' r
End

Inductive gas_origin_ptr_path:
  (!D lo explicit ctx func PG s G tn.
     ~s.vs_halted ==>
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) [] (OK s, G, tn)) /\
  (!D lo explicit ctx func PG s G tn left mid G1 tn1 right r G' tn'.
     gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) left (OK mid, G1, tn1) /\
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (mid, G1, tn1) right (r, G', tn') ==>
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) (left ++ right) (r, G', tn')) /\
  (!D lo explicit ctx func PG s G tn marks r G' tn'.
     gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (r, G', tn') /\ exit_result r ==>
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (r, G', tn')) /\
  (!D lo explicit ctx func PG G tn s bb post G' tn'.
     lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
     decode_stop G tn func s /\ allocas_from lo s /\
     (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
     gas_path ctx func s 0 (Abort Revert_abort post) /\
     (?fuel. run_from fuel ctx func s = Abort Revert_abort post /\
             ghost_run retaint fuel ctx func PG G tn s = (G', tn')) ==>
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) [] (Abort Revert_abort post, G', tn'))
End

Theorem gas_origin_ptr_path_false_cases:
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s,G,tn) marks (r,G',tn') <=>
    (marks = [] /\ r = OK s /\ G' = G /\ tn' = tn /\ ~s.vs_halted) \/
    (?left right mid G1 tn1.
       marks = left ++ right /\
       gas_origin_ptr_edge F (D,lo,explicit,ctx,func,PG)
         (s,G,tn) left (OK mid,G1,tn1) /\
       gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
         (mid,G1,tn1) right (r,G',tn')) \/
    (gas_origin_ptr_edge F (D,lo,explicit,ctx,func,PG)
       (s,G,tn) marks (r,G',tn') /\ exit_result r) \/
    (?bb post.
       marks = [] /\ r = Abort Revert_abort post /\
       lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
       decode_stop G tn func s /\ allocas_from lo s /\
       (ctx_has_dalloca ctx ==> allocas_below_fmp s) /\
       gas_path ctx func s 0 (Abort Revert_abort post) /\
       ?fuel. run_from fuel ctx func s = Abort Revert_abort post /\
              ghost_run F fuel ctx func PG G tn s = (G',tn'))
Proof
  CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [gas_origin_ptr_path_cases])) >>
  simp[] >> metis_tac[]
QED

Theorem gas_origin_ptr_path_decode_stop:
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  decode_stop G tn func s /\ ~s.vs_halted /\ allocas_from lo s /\
  (ctx_has_dalloca ctx ==> allocas_below_fmp s) ==>
  ?post G' tn'.
    (!D. gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG)
      (s,G,tn) [] (Abort Revert_abort post,G',tn')) /\
    gas_path ctx func s 0 (Abort Revert_abort post) /\
    post.vs_returndata = [] /\ post.vs_requests = s.vs_requests
Proof
  strip_tac >>
  drule_all decode_stop_at_block >> strip_tac >>
  drule_all (decode_abort_block_observations |> Q.INST [`fuel` |-> `0`]) >>
  disch_then (qspec_then `ctx` (qx_choose_then `post` strip_assume_tac)) >>
  drule_all decode_abort_prefix_gas_path >> strip_tac >>
  Cases_on `ghost_run F 0 ctx func PG G tn s` >>
  rename1 `ghost_run F 0 ctx func PG G tn s = (G',tn')` >>
  qexistsl_tac [`post`, `G'`, `tn'`] >> simp[] >>
  gen_tac >> irule (cj 4 gas_origin_ptr_path_rules) >>
  simp[run_from_def] >> qexists_tac `0` >> simp[]
QED

(* A focused call enters its child without claiming anything about the
   child's unexecuted suffix. Completed calls use the checked path edge. *)
Inductive gas_origin_ptr_focus:
  (!D lo explicit ctx func PG s G tn marks finish G' tn'.
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (OK finish, G', tn') ==>
     gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (func, PG, G', tn', finish)) /\
  (!D lo explicit ctx func PG s G tn left mid G1 tn1 right leaf leaf_pg leaf_g leaf_tn finish.
     gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) left (OK mid, G1, tn1) /\
     gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
       (mid, G1, tn1) right (leaf, leaf_pg, leaf_g, leaf_tn, finish) ==>
     gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) (left ++ right) (leaf, leaf_pg, leaf_g, leaf_tn, finish)) /\
  (!D lo explicit ctx func PG s G tn bb inst name ops callee entered
    marks leaf leaf_pg leaf_g leaf_tn finish.
     lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
     get_instruction bb s.vs_inst_idx = SOME inst /\
     inst.inst_opcode = INVOKE /\
     decode_invoke inst = SOME (name, ops) /\
     gas_invoke_entry (ctx, func) s callee entered /\
     ptr_inst_ok D lo 0 ctx func G tn inst s /\
     gas_origin_ptr_focus retaint
       (D, lo, explicit, ctx, callee, MAP (op_prov G) ops)
       (entered, FEMPTY, callee_entry_taint retaint G tn callee inst)
       marks (leaf, leaf_pg, leaf_g, leaf_tn, finish) ==>
     gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
       (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, finish))
End

Theorem gas_origin_ptr_path_projections:
  !D lo explicit ctx func PG s G tn marks r G' tn'.
    gas_origin_ptr_path retaint (D, lo, explicit, ctx, func, PG)
      (s, G, tn) marks (r, G', tn') ==>
    gas_origin_path T explicit ctx func s marks r /\
    gas_path_ptr retaint D lo ctx func PG G tn s (LENGTH marks) G' tn' r
Proof
  qsuff_tac
    `!cx st marks out.
       gas_origin_ptr_path retaint cx st marks out ==>
       case (cx, st, out) of
         ((D, lo, explicit, ctx, func, PG), (s, G, tn), (r, G', tn')) =>
           gas_origin_path T explicit ctx func s marks r /\
           gas_path_ptr retaint D lo ctx func PG G tn s (LENGTH marks) G' tn' r`
  >- (rpt strip_tac >>
      qpat_x_assum `!cx st marks out. _`
        (qspecl_then [`(D, lo, explicit, ctx, func, PG)`, `(s, G, tn)`,
                      `marks`, `(r, G', tn')`] mp_tac) >> simp[]) >>
  ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
  rpt gen_tac >> simp[gas_origin_ptr_edge_def, LENGTH_APPEND]
  >- metis_tac[cj 1 gas_origin_path_rules, cj 1 gas_path_ptr_rules]
  >- metis_tac[cj 2 gas_origin_path_rules, cj 2 gas_path_ptr_rules]
  >- metis_tac[cj 3 gas_origin_path_rules, cj 3 gas_path_ptr_rules] >>
  strip_tac >> conj_tac
  >- (drule_all decode_stop_at_block >> strip_tac >>
      drule_all gas_path_decode_abort_origin >> simp[]) >>
  irule (cj 4 gas_path_ptr_rules) >> simp[] >> metis_tac[]
QED

(* A joint edge has a single instruction fuel for its recorded sites,
   memory check and pointer ghost, even though the components hide fuel. *)
Theorem gas_origin_ptr_edge_common_fuel:
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
    (s, G, tn) marks (r, G', tn') ==>
  ~s.vs_halted /\
  ?fuel bb inst middle.
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    step_inst fuel ctx inst s = middle /\
    marks = MAP (\key. key IN explicit)
      (gas_events_step fuel ctx func.fn_name inst s) /\
    (revert_forward_at bb s.vs_inst_idx \/
     MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ decode_abort_prefix_at bb s \/
     mem_safe_step fuel ctx inst s) /\
    ptr_safe_step retaint D lo fuel ctx func PG G tn inst s /\
    ((?t. middle = OK t /\ ~is_terminator inst.inst_opcode /\
          ~t.vs_halted /\
          r = OK (t with vs_inst_idx := SUC s.vs_inst_idx) /\
          (G', tn') = ghost_step retaint fuel ctx PG G tn inst s) \/
     (?t. middle = OK t /\ is_terminator inst.inst_opcode /\
          t.vs_halted /\ r = Halt t /\ G' = G /\ tn' = tn) \/
     (?t target entered.
        middle = OK t /\ is_terminator inst.inst_opcode /\ ~t.vs_halted /\
        lookup_block t.vs_current_bb func.fn_blocks = SOME target /\
        eval_phis t target.bb_instructions = OK entered /\ ~entered.vs_halted /\
        r = OK (entered with vs_inst_idx :=
                  phi_prefix_length target.bb_instructions) /\
        G' = entry_prov func t G /\ tn' = entry_taint_vars func t tn) \/
     (?lbl. is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
            middle = OK (jump_to lbl s) /\ r = middle /\
            G' = G /\ tn' = tn) \/
     (exit_result middle /\ r = middle /\ G' = G /\ tn' = tn))
Proof
  rewrite_tac[gas_origin_ptr_edge_def] >>
  disch_then (CONJUNCTS_THEN2 mp_tac assume_tac) >>
  rewrite_tac[gas_origin_edge_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `a` (qx_choose_then `bb` (qx_choose_then `inst`
      (qx_choose_then `ma` (REPEAT_TCL CONJUNCTS_THEN assume_tac)))))) >>
  qpat_x_assum `gas_path_ptr_edge retaint _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
  rewrite_tac[gas_path_ptr_edge_def] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `b` (qx_choose_then `bb2` (qx_choose_then `inst2`
      (qx_choose_then `mb` (REPEAT_TCL CONJUNCTS_THEN assume_tac)))))) >>
  gnvs[] >>
  `!e. step_inst a ctx inst s <> Error e` by
    (metis_tac[fragExecTheory.exit_result_not_error, venomExecSemanticsTheory.exec_result_distinct]) >>
  `!e. step_inst b ctx inst s <> Error e` by
    (metis_tac[fragExecTheory.exit_result_not_error, venomExecSemanticsTheory.exec_result_distinct]) >>
  `step_inst a ctx inst s = step_inst b ctx inst s` by
    (Cases_on `a <= b` >>
     metis_tac[CONJUNCT1 venomExecProofsTheory.fuel_mono, arithmeticTheory.NOT_LESS_EQUAL, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  `ghost_step retaint a ctx PG G tn inst s = ghost_step retaint b ctx PG G tn inst s` by
    (Cases_on `a <= b` >>
     metis_tac[CONJUNCT1 ghost_fuel_mono_up, arithmeticTheory.NOT_LESS_EQUAL, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  `ptr_safe_step retaint D lo a ctx func PG G tn inst s` by
    (Cases_on `a <= b` >>
     metis_tac[CONJUNCT1 ptr_safe_fuel_mono_down,
               CONJUNCT1 ptr_safe_fuel_mono_up,
               arithmeticTheory.NOT_LESS_EQUAL, arithmeticTheory.LESS_IMP_LESS_OR_EQ]) >>
  qexists_tac `a` >> simp[]
QED

Theorem gas_origin_ptr_focus_origin:
  !D lo explicit ctx func PG s G tn marks leaf leaf_pg leaf_g leaf_tn stop_state.
    gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
      (s, G, tn) marks (leaf, leaf_pg, leaf_g, leaf_tn, stop_state) ==>
    gas_origin_focus T explicit (ctx, func) s marks (leaf, stop_state)
Proof
  qsuff_tac
    `!cx st marks out.
       gas_origin_ptr_focus retaint cx st marks out ==>
       case (cx, st, out) of
         ((D, lo, explicit, ctx, func, PG), (s, G, tn),
          (leaf, leaf_pg, leaf_g, leaf_tn, end_state)) =>
           gas_origin_focus T explicit (ctx, func) s marks (leaf, end_state)`
  >- (rpt strip_tac >>
      first_x_assum
        (qspecl_then [`(D, lo, explicit, ctx, func, PG)`, `(s, G, tn)`,
                      `marks`, `(leaf, leaf_pg, leaf_g, leaf_tn, stop_state)`]
                     mp_tac) >> simp[]) >>
  ho_match_mp_tac gas_origin_ptr_focus_ind >> rpt conj_tac >>
  rpt gen_tac >> simp[] >> strip_tac >>
  metis_tac[gas_origin_ptr_path_projections, gas_origin_focus_rules]
QED

Theorem gas_origin_ptr_path_append:
  !cx st left out.
    gas_origin_ptr_path retaint cx st left out ==>
    !mid G1 tn1 right r G2 tn2.
      out = (OK mid, G1, tn1) /\
      gas_origin_ptr_path retaint cx (mid, G1, tn1) right (r, G2, tn2) ==>
      gas_origin_ptr_path retaint cx st (left ++ right) (r, G2, tn2)
Proof
  ho_match_mp_tac gas_origin_ptr_path_ind >> rpt conj_tac >>
  rpt gen_tac >> simp[] >> rpt strip_tac
  >- metis_tac[gas_origin_ptr_path_rules, APPEND_ASSOC]
  >> gvs[fragExecTheory.exit_result_def]
QED

Theorem gas_origin_ptr_edge_ok_readings:
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
    (s, G, tn) marks (OK mid, G', tn') ==>
  mid.vs_gas_readings = DROP (LENGTH marks) s.vs_gas_readings
Proof
  strip_tac >> drule gas_origin_ptr_edge_common_fuel >> strip_tac >>
  qspecl_then [`fuel`, `ctx`, `inst`, `s`] mp_tac (cj 1 gas_count_suffix) >>
  Cases_on `step_inst fuel ctx inst s` >>
  gvs[cj 1 gas_events_length, gas_count_suffix_def, exit_result_def] >>
  imp_res_tac gas_count_phis_ok >> simp[]
QED

(* An edge runs a real instruction: a PHI outside the block's PHI prefix
   errors, and an edge never errors. *)
Theorem gas_origin_ptr_edge_not_phi:
  gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
    (s, G, tn) marks (r, G', tn') ==>
  ?bb inst.
    lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    inst.inst_opcode <> PHI
Proof
  strip_tac >> drule gas_origin_ptr_edge_common_fuel >> strip_tac >>
  qexistsl_tac [`bb`, `inst`] >> simp[] >> strip_tac >>
  qspecl_then [`fuel`, `ctx`, `inst`, `s`] mp_tac step_inst_phi_error >>
  simp[] >> strip_tac >> gvs[] >> imp_res_tac exit_result_not_error >> gvs[]
QED

(* A focus with marks left starts with an edge of its function, or enters
   the callee of the INVOKE it stands at. *)
Theorem gas_origin_ptr_focus_first:
  !cx st m out.
    gas_origin_ptr_focus retaint cx st m out ==>
    !D lo explicit ctx func PG s G tn.
      cx = (D, lo, explicit, ctx, func, PG) /\ st = (s, G, tn) /\
      m <> [] ==>
      (?left mid G1 tn1 right.
         gas_origin_ptr_edge retaint (D, lo, explicit, ctx, func, PG)
           (s, G, tn) left (OK mid, G1, tn1) /\
         gas_origin_ptr_focus retaint (D, lo, explicit, ctx, func, PG)
           (mid, G1, tn1) right out /\
         m = left ++ right) \/
      (?bb inst name ops callee entered.
         lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
         get_instruction bb s.vs_inst_idx = SOME inst /\
         inst.inst_opcode = INVOKE /\
         decode_invoke inst = SOME (name, ops) /\
         gas_invoke_entry (ctx, func) s callee entered /\
         ptr_inst_ok D lo 0 ctx func G tn inst s /\
         gas_origin_ptr_focus retaint
           (D, lo, explicit, ctx, callee, MAP (op_prov G) ops)
           (entered, FEMPTY, callee_entry_taint retaint G tn callee inst) m out)
Proof
  ho_match_mp_tac gas_origin_ptr_focus_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >> gvs[]
  >- (qpat_x_assum `gas_origin_ptr_path retaint _ _ _ _` mp_tac >>
      simp[Once gas_origin_ptr_path_cases] >> rw[] >>
      gvs[exit_result_def] >>
      disj1_tac >> metis_tac[gas_origin_ptr_focus_rules])
  >- (qpat_x_assum `gas_origin_ptr_path retaint _ _ _ _` mp_tac >>
      simp[Once gas_origin_ptr_path_cases] >> strip_tac >>
      gvs[exit_result_def]
      >~ [`gas_origin_ptr_path retaint _ _ r1 (OK _, _, _)`]
      >- (disj1_tac >>
          rename1 `gas_origin_ptr_edge retaint _ _ l1 (OK m1, G2, tn2)` >>
          qexistsl_tac [`l1`, `m1`, `G2`, `tn2`, `r1 ++ m`] >> simp[] >>
          irule (cj 2 gas_origin_ptr_focus_rules) >> metis_tac[]) >>
      metis_tac[]) >>
  disj2_tac >> metis_tac[]
QED
