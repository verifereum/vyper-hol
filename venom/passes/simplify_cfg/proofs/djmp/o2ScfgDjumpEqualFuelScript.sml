Theory o2ScfgDjumpEqualFuel
Ancestors
  o2ScfgDjumpStickyShape o2ScfgDjumpFrame simplifyCfgInvariant
  simplifyCfgLabelProps unitLabelMapIdentity list
  o2ScfgDjumpInvariantDefs o2MiddleStretchDefs o2DataLayout o2UnitShapeDefs
  simplifyCfgDefs o1PassLift ctxLookupAgree venomWf venomState venomExecSemantics

Triviality scfg_preserves_calls_within:
  fn_calls_within Calls f ==> fn_calls_within Calls (simplify_cfg_fn f)
Proof
  simp[fn_calls_within_def, EVERY_MEM, inst_calls_within_def] >>
  rpt strip_tac >> rename1 `MEM i (fn_insts (simplify_cfg_fn f))` >>
  `i.inst_operands = Label nm :: ops` by fs[decode_invoke_def, AllCaseEqs()] >>
  `MEM nm (simplify_cfg_fn_invoke_labels (simplify_cfg_fn f))` by
    metis_tac[simplify_cfg_fn_invoke_labels_mem, fn_insts_MEM] >>
  `MEM nm (simplify_cfg_fn_invoke_labels f)` by
    metis_tac[simplify_cfg_fn_with_labels_no_new_call_edges, simplify_cfg_fn_with_labels_fst] >>
  qpat_x_assum `MEM nm (simplify_cfg_fn_invoke_labels f)`
    (strip_assume_tac o REWRITE_RULE [simplify_cfg_fn_invoke_labels_mem]) >>
  `decode_invoke inst = SOME (nm,operands)` by simp[decode_invoke_def] >>
  metis_tac[fn_insts_MEM]
QED

Triviality scfg_preserves_no_memtop:
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f) ==>
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts (simplify_cfg_fn f))
Proof
  strip_tac >>
  mp_tac (Q.INST [`R` |-> `\op. op <> MEMTOP`] simplify_cfg_fn_with_labels_opcodes) >>
  simp[simplify_cfg_fn_with_labels_fst]
QED

(* Forward execution preserves fuel. Reverse execution recovers a source fuel. *)
Theorem o2_simplify_cfg_same_map_step:
  !C form name Calls X X' f f' s t.
    f = form 41 name /\ f' = form 42 name /\ f' = simplify_cfg_fn f /\
    X = stretch_ctx C form 41 name /\ X' = stretch_ctx C form 42 name /\
    wf_function f /\ fn_inst_wf f /\ fn_shape_ok_at ShapeO2 f /\
    first_block_no_preds f /\ simplify_cfg_fn_ok f /\ scfg_djmp_inv F f /\
    EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f) /\
    EVERY (\fn. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts fn)) X.ctx_functions /\
    ctx_agree Calls X X' /\ fn_calls_within Calls f /\
    fn_entry_state f s /\ fn_entry_state f' t /\
    s.vs_params = t.vs_params /\ s.vs_return_pc_token = t.vs_return_pc_token /\
    mid_frame_eq (s with vs_gas_readings := t.vs_gas_readings) t ==>
    runs_rel mid_res
      (\fuel. run_blocks fuel X f (s with vs_gas_readings := t.vs_gas_readings))
      (\fuel. run_blocks fuel X' f' t)
Proof
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `EVERY o2_label_positions_ok (fn_insts f)` by
    fs[fn_shape_ok_at_def, inst_shape_ok_at_def, EVERY_MEM] >>
  `fn_bisim_fuel I f f' /\ fn_bisim f f'` by
    metis_tac[simplify_cfg_djmp_bisim_o2] >>
  `fn_calls_within Calls f'` by metis_tac[scfg_preserves_calls_within] >>
  `EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f')` by
    metis_tac[scfg_preserves_no_memtop] >>
  `fn_entry_state f (s with vs_gas_readings := t.vs_gas_readings)` by
    fs[fn_entry_state_def] >>
  irule scfg_equal_fuel_finish >> simp[] >>
  qexists_tac `Calls` >> gvs[]
QED
