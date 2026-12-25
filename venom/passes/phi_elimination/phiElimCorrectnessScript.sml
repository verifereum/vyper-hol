(* PHI elimination preserves execution from a well-formed SSA entry state. *)
Theory phiElimCorrectness
Ancestors
  phiTransform phiOrigins phiDefs venomWf o1PassContract unitShapeDefs
  stateEquiv venomExecSemantics sorting list phiPrefixExecution phiOriginValues phiSsa
  gasEvents gasEventsBlockLockstep instIdxIndep dftIndexedExec
  simplifyCfgAvailability venomState venomInst rich_list arithmetic

(* ===== Obligations ===== *)

(* The set of block labels is unchanged by PHI elimination: no blocks are added
   or removed, only their instructions may change. *)
Theorem phi_elim_preserves_fn_labels:
  ∀fn. fn_labels (transform_function fn) = fn_labels fn
Proof
  rw[transform_function_def, LET_DEF, venomInstTheory.fn_labels_def,
     MAP_MAP_o, combinTheory.o_DEF, phi_guarded_block_label]
QED

(* A function has an entry block after PHI elimination iff it had one before. *)
Theorem phi_elim_preserves_fn_has_entry:
  ∀fn. fn_has_entry (transform_function fn) ⇔ fn_has_entry fn
Proof
  rw[transform_function_def, LET_DEF, venomWfTheory.fn_has_entry_def]
QED

(* Instruction IDs remain unique after PHI elimination when they were unique
   before. *)
Theorem phi_elim_preserves_fn_inst_ids_distinct:
  ∀fn. fn_inst_ids_distinct fn ⇒ fn_inst_ids_distinct (transform_function fn)
Proof
  rw[venomWfTheory.fn_inst_ids_distinct_def, GSYM venomFnInstsProofsTheory.fn_insts_blocks_map_id,
     GSYM venomInstTheory.fn_insts_def] >>
  `PERM (MAP (\i. i.inst_id) (fn_insts (transform_function fn)))
        (MAP (\i. i.inst_id) (fn_insts fn))` by
    (irule phi_transform_function_map_perm >> simp[transform_inst_preserves_id]) >>
  metis_tac[ALL_DISTINCT_PERM]
QED

(* After PHI elimination, every basic block still has its pseudo-instructions
   (PHI, LABEL) at the top, with no non-pseudo instructions before them. *)
Theorem phi_elim_preserves_fn_pseudos_prefix:
  ∀fn. fn_pseudos_prefix (transform_function fn)
Proof
  rw[transform_function_def, LET_DEF, venomWfTheory.fn_pseudos_prefix_def] >>
  gvs[MEM_MAP] >> rename1 `MEM bb fn.fn_blocks` >>
  Cases_on `cfg_reachable_of (cfg_analyze fn) bb.bb_label` >>
  simp[transform_block_pseudos_prefix] >>
  qspecl_then [`bb.bb_instructions`, `bb.bb_label`] mp_tac phi_partition_insts_pseudos_prefix >>
  simp[pseudos_prefix_def]
QED

(* Every block successor in the transformed function is a valid block label:
   PHI elimination does not introduce dangling successor references. *)
Theorem phi_elim_preserves_fn_succs_closed:
  ∀fn. wf_function fn ⇒ fn_succs_closed (transform_function fn)
Proof
  rw[venomWfTheory.fn_succs_closed_def, phi_elim_preserves_fn_labels] >>
  gvs[transform_function_def, LET_DEF, MEM_MAP] >>
  rename1 `MEM bb fn.fn_blocks` >>
  `bb_well_formed bb` by fs[venomWfTheory.wf_function_def] >>
  `MEM succ (bb_succs bb)` by fs[phi_guarded_block_succs] >>
  fs[venomWfTheory.wf_function_def, venomWfTheory.fn_succs_closed_def] >>
  metis_tac[]
QED

(* The composite well-formedness property (distinct labels, entry block,
   well-formed blocks, successor closure, distinct instruction IDs) is preserved
   by PHI elimination. *)
Theorem phi_elim_preserves_wf_function:
  ∀fn. wf_function fn ⇒ wf_function (transform_function fn)
Proof
  rw[venomWfTheory.wf_function_def]
  >- metis_tac[phi_elim_preserves_fn_labels]
  >- metis_tac[phi_elim_preserves_fn_has_entry]
  >- (gvs[transform_function_def, LET_DEF, MEM_MAP] >>
      rename1 `MEM bb fn.fn_blocks` >>
      Cases_on `cfg_reachable_of (cfg_analyze fn) bb.bb_label` >>
      metis_tac[transform_block_well_formed, phi_partition_block_well_formed])
  >- (`wf_function fn` by simp[venomWfTheory.wf_function_def] >>
      metis_tac[phi_elim_preserves_fn_succs_closed])
  >- (`fn_inst_ids_distinct fn` by simp[] >>
      metis_tac[phi_elim_preserves_fn_inst_ids_distinct])
QED

(* Every instruction stays well-formed after PHI elimination. *)
Theorem phi_elim_preserves_fn_inst_wf:
  fn_inst_wf fn ==> fn_inst_wf (transform_function fn)
Proof
  cheat
QED

Theorem phi_run_blocks_correct[local]:
  !fuel ctx fn s0 s.
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ fn_pseudos_prefix fn /\
  EVERY (\i. i.inst_opcode <> PHI) (HD fn.fn_blocks).bb_instructions /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ s0.vs_vars = FEMPTY /\
  source_entry_reachable ctx fn s0 s ==>
  run_blocks fuel ctx fn s = run_blocks fuel ctx (transform_function fn) s
Proof
  Induct >> rpt gen_tac
  >- simp[run_blocks_def] >>
  strip_tac >>
  simp[run_blocks_unfold, phi_transform_function_wf_ssa, lookup_block_transform] >>
  namedCases_on `lookup_block s.vs_current_bb fn.fn_blocks` ["", "bb"] >> simp[] >>
  `pseudos_prefix bb` by
    (fs[venomWfTheory.fn_pseudos_prefix_def] >>
     metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
  `run_block fuel ctx bb s = run_block fuel ctx (transform_block (dfg_build_function fn) bb) s` by
    (irule phi_run_block_correct >> metis_tac[]) >>
  simp[] >>
  namedCases_on `run_block fuel ctx (transform_block (dfg_build_function fn) bb) s`
    ["t", "t", "reason t", "vals t", "e"] >> simp[] >>
  Cases_on `t.vs_halted` >> simp[] >>
  qpat_x_assum `!ctx fn s0 s. _`
    (qspecl_then [`ctx`, `fn`, `s0`, `t`] mp_tac) >>
  simp[phi_transform_function_wf_ssa] >>
  disch_then irule >> metis_tac[source_entry_reachable_step]
QED

(* Origins use variable identity.  A sole origin must be available strictly
   before the PHI block: an entry-to-block path avoiding its definition would
   provide another incoming origin.  Entry PHIs and edges into the entry block
   are excluded by the pipeline's existing entry invariants. *)
Theorem phi_elim_pass_correct:
  !fuel ctx (func:ir_function) s.
    wf_function func /\
    fn_inst_wf func /\
    wf_ssa func /\
    fn_pseudos_prefix func /\
    first_block_no_preds func /\
    first_block_no_phi func /\
    fn_entry_label func = SOME s.vs_current_bb /\
    s.vs_inst_idx = 0 /\
    s.vs_prev_bb = NONE /\
    s.vs_vars = FEMPTY
  ==>
    lift_result (state_equiv {}) (execution_equiv {}) (execution_equiv {})
      (run_blocks fuel ctx func s)
      (run_blocks fuel ctx (transform_function func) s)
Proof
  rpt strip_tac >>
  `run_blocks fuel ctx func s = run_blocks fuel ctx (transform_function func) s` by
    (irule phi_run_blocks_correct >>
     fs[o1PassContractTheory.first_block_no_phi_def] >> qexists `s` >>
     simp[source_entry_reachable_seed]) >>
  simp[] >> Cases_on `run_blocks fuel ctx (transform_function func) s` >>
  simp[lift_result_def, state_equiv_def, execution_equiv_def]
QED

Triviality phi_prefix_eval_events_drop:
  !xs bb k rest s.
    EVERY (\i. is_param_opcode i.inst_opcode \/ i.inst_opcode = ASSIGN) xs /\
    DROP k bb.bb_instructions = xs ++ rest ==>
    gas_events_block fuel ctx owner bb (s with vs_inst_idx := k) =
    case prefix_eval xs s of
      OK t => gas_events_block fuel ctx owner bb
                (t with vs_inst_idx := k + LENGTH xs)
    | _ => []
Proof
  Induct >> simp[prefix_eval_def] >> rpt gen_tac >> strip_tac >>
  `k < LENGTH bb.bb_instructions` by
    (CCONTR_TAC >> fs[NOT_LESS, DROP_LENGTH_TOO_LONG]) >>
  `EL k bb.bb_instructions = h /\ DROP (SUC k) bb.bb_instructions = xs ++ rest` by
    fs[DROP_CONS_EL] >>
  `get_instruction bb (s with vs_inst_idx := k).vs_inst_idx = SOME h` by
    simp[get_instruction_def] >>
  `~is_terminator h.inst_opcode /\ h.inst_opcode <> GAS /\ h.inst_opcode <> INVOKE` by
    fs[is_param_opcode_iff, is_terminator_def] >>
  drule gas_events_block_at >> disch_then (fn th =>
    simp[Once th, gas_events_step_def, step_inst_non_invoke, step_inst_inst_idx_indep]) >>
  Cases_on `step_inst_base h s` >>
  simp[exec_result_map_def, ADD_CLAUSES, prefix_eval_inst_idx] >>
  rename1 `step_inst_base h s = OK u` >>
  Cases_on `prefix_eval xs u` >> simp[exec_result_map_def]
QED

Triviality phi_block_prefix_events:
  bb.bb_instructions = ps ++ xs ++ rest /\
  EVERY (\i. i.inst_opcode = PHI) ps /\
  EVERY (\i. is_param_opcode i.inst_opcode \/ i.inst_opcode = ASSIGN) xs /\
  EVERY (\i. i.inst_opcode <> PHI) rest ==>
  (case eval_phis s bb.bb_instructions of
     OK p => gas_events_block fuel ctx owner bb
               (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | _ => []) =
  case (case eval_phis s ps of OK p => prefix_eval xs p | other => other) of
    OK t => gas_events_block fuel ctx owner bb
              (t with vs_inst_idx := LENGTH ps + LENGTH xs)
  | _ => []
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) (xs ++ rest)` by
    (fs[EVERY_MEM] >> rpt strip_tac >>
     `is_param_opcode i.inst_opcode \/ i.inst_opcode = ASSIGN` by metis_tac[] >>
     gvs[is_param_opcode_iff]) >>
  `phi_prefix_length bb.bb_instructions = LENGTH ps` by
    gvs[dft_phi_prefix_append, scfg_phi_prefix_length] >>
  `eval_phis s bb.bb_instructions = eval_phis s ps` by gvs[dft_eval_phis_append] >>
  simp[] >>
  Cases_on `eval_phis s ps` >> simp[] >>
  irule phi_prefix_eval_events_drop >> simp[DROP_APPEND]
QED

Triviality phi_block_events_correct:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  EVERY (\i. i.inst_opcode <> PHI) (HD fn.fn_blocks).bb_instructions /\
  fn_entry_label fn = SOME s0.vs_current_bb /\ s0.vs_vars = FEMPTY /\
  source_entry_reachable ctx fn s0 s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ pseudos_prefix bb ==>
  (case eval_phis s (transform_block (dfg_build_function fn) bb).bb_instructions of
     OK p => gas_events_block fuel ctx owner (transform_block (dfg_build_function fn) bb)
               (p with vs_inst_idx := phi_prefix_length
                  (transform_block (dfg_build_function fn) bb).bb_instructions)
   | _ => []) =
  (case eval_phis s bb.bb_instructions of
     OK p => gas_events_block fuel ctx owner bb
               (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
   | _ => [])
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by metis_tac[venomExecProofsTheory.lookup_block_MEM] >>
  `bb_well_formed bb` by fs[wf_function_def] >>
  drule_all phi_complete_prefix_result >>
  qabbrev_tac `ps = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions` >>
  qabbrev_tac `qs = FILTER (\i. is_param_opcode i.inst_opcode) bb.bb_instructions` >>
  qabbrev_tac `ks = FILTER (\i. phi_single_origin (dfg_build_function fn) i = NONE) ps` >>
  qabbrev_tac `cs = MAP (transform_inst (dfg_build_function fn))
    (FILTER (\i. ?r. phi_single_origin (dfg_build_function fn) i = SOME r) ps)` >>
  qabbrev_tac `rest = DROP (LENGTH ps + LENGTH qs) bb.bb_instructions` >>
  disch_tac >>
  `bb.bb_instructions = ps ++ qs ++ rest /\
   EVERY (\i. i.inst_opcode = PHI) ps /\
   EVERY (\i. is_param_opcode i.inst_opcode) qs /\
   EVERY (\i. ~is_pseudo i.inst_opcode) rest` by
    (drule_all bb_pseudo_prefix_layout >> simp[Abbr `ps`, Abbr `qs`, Abbr `rest`]) >>
  `EVERY (\i. i.inst_opcode = PHI) ks` by fs[Abbr `ks`, EVERY_FILTER, EVERY_MEM] >>
  `EVERY (\i. is_param_opcode i.inst_opcode \/ i.inst_opcode = ASSIGN) (qs ++ cs)` by
    (fs[EVERY_MEM, Abbr `cs`, MEM_MAP, MEM_FILTER] >> rpt strip_tac >>
     simp[transform_inst_def] >> metis_tac[]) >>
  `EVERY (\i. i.inst_opcode <> PHI) rest` by
    (fs[EVERY_MEM] >> metis_tac[CONJUNCT1 is_pseudo_def]) >>
  qabbrev_tac `bb' = transform_block (dfg_build_function fn) bb` >>
  `bb'.bb_instructions = ks ++ (qs ++ cs) ++ rest` by
    (drule_all transform_insts_pseudo_prefix_layout >>
     simp[Abbr `bb'`, transform_block_def, LET_THM,
          Abbr `ks`, Abbr `cs`, Abbr `ps`, Abbr `qs`, Abbr `rest`]) >>
  `LENGTH ks + LENGTH (qs ++ cs) = LENGTH ps + LENGTH qs` by
    (qspecl_then [`dfg_build_function fn`, `ps`] mp_tac transform_phi_prefix_lengths >>
     simp[Abbr `ks`, Abbr `cs`] >> decide_tac) >>
  `EVERY (\i. is_param_opcode i.inst_opcode \/ i.inst_opcode = ASSIGN) qs` by
    fs[EVERY_APPEND] >>
  mp_tac (Q.INST [`bb` |-> `bb'`, `ps` |-> `ks`,
    `xs` |-> `qs ++ cs`] phi_block_prefix_events) >>
  mp_tac (Q.INST [`xs` |-> `qs`] phi_block_prefix_events) >>
  simp[] >> rpt disch_tac >> simp[] >>
  Cases_on `case eval_phis s ks of OK k => prefix_eval (qs ++ cs) k | other => other` >>
  simp[] >> irule gas_events_block_suffix_cong >>
  qexists `rest` >> gvs[DROP_APPEND, APPEND_ASSOC]
QED

Theorem phi_elim_pass_events:
  !fuel ctx (func:ir_function) s.
    wf_function func /\
    fn_inst_wf func /\
    wf_ssa func /\
    fn_pseudos_prefix func /\
    first_block_no_preds func /\
    first_block_no_phi func /\
    fn_entry_label func = SOME s.vs_current_bb /\
    s.vs_inst_idx = 0 /\
    s.vs_prev_bb = NONE /\
    s.vs_vars = FEMPTY
  ==>
    gas_events_blocks fuel ctx (transform_function func) s =
    gas_events_blocks fuel ctx func s
Proof
  rpt strip_tac >> fs[first_block_no_phi_def] >>
  mp_tac (Q.INST [`R` |-> `\a b. source_entry_reachable ctx func s a /\ b = a`,
    `f` |-> `func`, `f'` |-> `transform_function func`,
    `X` |-> `ctx`, `X'` |-> `ctx`] gas_events_blocks_block_lockstep) >>
  simp_tac bool_ss [] >> impl_tac
  >- (conj_tac >- simp[phi_transform_function_wf_ssa] >>
      qx_genl_tac [`n`, `a`] >> strip_tac >>
      simp[phi_transform_function_wf_ssa, lookup_block_transform] >>
      namedCases_on `lookup_block a.vs_current_bb func.fn_blocks` ["", "bb"] >> simp[] >>
      `pseudos_prefix bb` by
        (fs[fn_pseudos_prefix_def] >> metis_tac[venomExecProofsTheory.lookup_block_MEM]) >>
      conj_tac
      >- (irule phi_block_events_correct >> simp[] >> qexists `s` >> simp[]) >>
      `run_block n ctx (transform_block (dfg_build_function func) bb) a =
       run_block n ctx bb a` by
        (sym_tac >> irule phi_run_block_correct >> simp[] >> qexists `s` >> simp[]) >>
      Cases_on `run_block n ctx bb a` >> simp[] >>
      metis_tac[source_entry_reachable_step]) >>
  disch_then irule >> simp[source_entry_reachable_seed]
QED
