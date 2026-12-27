Theory midAc49Block
Ancestors
  passTransformProofs[qualified]
  midAc49Suffix midAc49ListEvents acMergeCursorProofs acMergeRuntimeProofs
  acRuntimeInvariantDefs acBlockSimulationProofs acBlockTransformProofs acSupplyProofs acRuntimePhiProofs
  runInstsExecBlockProps analysisSimDefs instIdxIndep execEquivProofs stateEquiv stateEquivProps stateFrame
  venomWf venomWfProps venomExecSemantics venomExecProofs venomExecProps
  venomState venomInst irSupplyFreshProps irSupply assertCombinerDefs
  acMergeCursorDefs acMergeSimulationProofs gasEvents list rich_list pred_set

Theorem ac_merge_runtime_idx:
  ac_merge_runtime fn bb off n (s with vs_inst_idx := k) =
  ac_merge_runtime fn bb off n s
Proof
  simp[ac_merge_runtime_def,venom_state_component_equality]
QED

Theorem ac_execution_equiv_idx:
  execution_equiv X (s with vs_inst_idx := j) (t with vs_inst_idx := k) =
  execution_equiv X s t
Proof
  simp[execution_equiv_def,lookup_var_def]
QED

Theorem ac_normal_raw_block:
  bb_well_formed bb /\ bb_well_formed bt /\
  j < LENGTH bb.bb_instructions /\ k < LENGTH bt.bb_instructions /\
  (case run_insts fuel C (DROP j bb.bb_instructions) s of
     OK u => extra = [] /\ ?v. run_insts fuel D (DROP k bt.bb_instructions) t = OK v /\
       ac_merge_runtime fn bb j (LENGTH (DROP j bb.bb_instructions)) u /\ state_equiv X u v
   | Halt u => extra = [] /\ ?v. run_insts fuel D (DROP k bt.bb_instructions) t = Halt v /\ execution_equiv X u v
   | IntRet a u => extra = [] /\ ?v. run_insts fuel D (DROP k bt.bb_instructions) t = IntRet a v /\ execution_equiv X u v
   | _ => T) ==>
  (case exec_block fuel C bb (s with vs_inst_idx := j) of
     OK u => extra = [] /\ ?v. exec_block fuel D bt (t with vs_inst_idx := k) = OK v /\
       ac_merge_runtime fn bb j (LENGTH (DROP j bb.bb_instructions)) u /\ state_equiv X u v
   | Halt u => extra = [] /\ ?v. exec_block fuel D bt (t with vs_inst_idx := k) = Halt v /\ execution_equiv X u v
   | IntRet a u => extra = [] /\ ?v. exec_block fuel D bt (t with vs_inst_idx := k) = IntRet a v /\ execution_equiv X u v
   | _ => T)
Proof
  strip_tac >>
  qspecl_then [`fuel`,`C`,`bb`,`s`,`j`] mp_tac exec_block_run_insts >> simp[] >> strip_tac >>
  qspecl_then [`fuel`,`D`,`bt`,`t`,`k`] mp_tac exec_block_run_insts >> simp[] >> strip_tac >>
  Cases_on `run_insts fuel C (DROP j bb.bb_instructions) s` >> gvs[]
  >- suspend "ok"
  >- suspend "halt"
  >- (Cases_on `exec_block fuel C bb (s with vs_inst_idx := j)` >> gvs[result_idx_zero_def,exec_result_map_def,result_halt_wrap_def])
  >- suspend "intret" >>
  Cases_on `exec_block fuel C bb (s with vs_inst_idx := j)` >> gvs[result_idx_zero_def,exec_result_map_def,result_halt_wrap_def]
QED

Resume ac_normal_raw_block[ok]:
  `!s t. state_equiv X s t ==> s.vs_halted = t.vs_halted` by
    simp[state_equiv_def,execution_equiv_def,execution_frame_def,venom_state_component_equality] >>
  rename1 `run_insts fuel C _ s = OK u` >>
  rename1 `run_insts fuel D _ t = OK z` >>
  `z.vs_halted = u.vs_halted` by metis_tac[] >>
  Cases_on `u.vs_halted` >>
  Cases_on `exec_block fuel C bb (s with vs_inst_idx := j)` >>
  Cases_on `exec_block fuel D bt (t with vs_inst_idx := k)` >>
  gvs[result_idx_zero_def,exec_result_map_def,result_halt_wrap_def] >>
  imp_res_tac exec_block_OK_inst_idx_0 >> gvs[] >>
  metis_tac[ac_merge_runtime_idx,state_equiv_inst_idx,state_equiv_def,ac_execution_equiv_idx]
QED

Resume ac_normal_raw_block[halt]:
  Cases_on `exec_block fuel C bb (s with vs_inst_idx := j)` >>
  Cases_on `exec_block fuel D bt (t with vs_inst_idx := k)` >>
  gvs[result_idx_zero_def,exec_result_map_def,result_halt_wrap_def] >>
  metis_tac[ac_execution_equiv_idx]
QED

Resume ac_normal_raw_block[intret]:
  Cases_on `exec_block fuel C bb (s with vs_inst_idx := j)` >>
  Cases_on `exec_block fuel D bt (t with vs_inst_idx := k)` >>
  gvs[result_idx_zero_def,exec_result_map_def,result_halt_wrap_def] >>
  metis_tac[ac_execution_equiv_idx]
QED
Finalise ac_normal_raw_block

Theorem ac_block_event_prefix:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  ir_supply_covers_fn su fn /\ ac_cursor_inv fn bb 0 s /\
  ac_transform_block (dfg_build_function fn) su0 bb = (bt,st) /\
  (set st.irs_used_vars DIFF set su0.irs_used_vars) SUBSET ac_fresh_vars su fn /\
  state_equiv (ac_fresh_vars su fn) s t /\
  eval_phis s bb.bb_instructions = OK p /\
  (!i u v. MEM i (fn_insts fn) /\ state_equiv (ac_fresh_vars su fn) u v ==>
    ?extra. gas_events_step fuel D owner i v = gas_events_step fuel C owner i u ++ extra /\
    (case step_inst fuel C i u of
       OK u' => extra = [] /\ ?v'. step_inst fuel D i v = OK v' /\ state_equiv (ac_fresh_vars su fn) u' v'
     | Halt u' => extra = [] /\ ?v'. step_inst fuel D i v = Halt v' /\ execution_equiv (ac_fresh_vars su fn) u' v'
     | IntRet a u' => extra = [] /\ ?v'. step_inst fuel D i v = IntRet a v' /\ execution_equiv (ac_fresh_vars su fn) u' v'
     | _ => T)) ==>
  ?q extra.
    eval_phis t bt.bb_instructions = OK q /\
    gas_events_block fuel D owner bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) =
      gas_events_block fuel C owner bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) ++ extra /\
    (case exec_block fuel C bb (p with vs_inst_idx := phi_prefix_length bb.bb_instructions) of
       OK u => extra = [] /\ ?v. exec_block fuel D bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = OK v /\
         ac_merge_runtime fn bb (phi_prefix_length bb.bb_instructions)
           (LENGTH (DROP (phi_prefix_length bb.bb_instructions) bb.bb_instructions)) u /\
         state_equiv (ac_fresh_vars su fn) u v
     | Halt u => extra = [] /\ ?v. exec_block fuel D bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = Halt v /\ execution_equiv (ac_fresh_vars su fn) u v
     | IntRet a u => extra = [] /\ ?v. exec_block fuel D bt (q with vs_inst_idx := phi_prefix_length bt.bb_instructions) = IntRet a v /\ execution_equiv (ac_fresh_vars su fn) u v
     | _ => T)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks` by gvs[ac_cursor_inv_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) bb.bb_instructions)` by
    metis_tac[mmWfProofsTheory.fn_inst_ids_distinct_block,wf_function_def] >>
  `bb_well_formed bt` by metis_tac[ac_transform_block_shape] >>
  drule_all ac_transform_block_phi_boundary >> strip_tac >>
  `?q. eval_phis t bb.bb_instructions = OK q /\ state_equiv (ac_fresh_vars su fn) p q` by
    (irule eval_phis_state_equiv >> simp[] >> reverse conj_tac
     >- (qexists `s` >> simp[]) >> simp[EVERY_MEM] >>
     metis_tac[ac_fresh_vars_original_operand,unitShapeDefsTheory.MEM_fn_insts_blocks_iff,fn_insts_def]) >>
  `ac_merge_runtime fn bb (phi_prefix_length bb.bb_instructions) 0 p` by
    (drule_all ac_cursor_inv_phis >> strip_tac >>
     drule eval_phis_preserves_current_bb >> strip_tac >>
     simp[ac_merge_runtime_def] >>
     `p with <|vs_current_bb := bb.bb_label; vs_inst_idx := phi_prefix_length bb.bb_instructions|> =
       p with vs_inst_idx := phi_prefix_length bb.bb_instructions` by
       gvs[ac_cursor_inv_def,venom_state_component_equality] >> metis_tac[]) >>
  qabbrev_tac `off = phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `xs = DROP off bb.bb_instructions` >>
  qabbrev_tac `cs = ac_scan_block (dfg_build_function fn) xs NONE` >>
  qabbrev_tac `shape = ac_merge_static xs cs su0 st` >>
  qabbrev_tac `pending = (ac_merge_pending xs cs : num -> (num # operand) list -> ir_supply -> (num # operand) option)` >>
  `EVERY (\i. i.inst_opcode <> PHI) xs` by
    metis_tac[Abbr `xs`,Abbr `off`,passTransformProofsTheory.ao_main_block_nonphi_suffix] >>
  `!i v. MEM i xs /\ (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==> v NOTIN ac_fresh_vars su fn` by
    (rpt gen_tac >> strip_tac >>
     `MEM i bb.bb_instructions` by metis_tac[MEM_DROP_IMP,Abbr `xs`] >>
     `MEM v (inst_ir_vars i)` by
       fs[inst_ir_vars_def,inst_uses_def,passSharedDefsTheory.MEM_operand_vars_eq_Var] >>
     `MEM v (block_ir_vars bb)` by
       (simp[block_ir_vars_def,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     `MEM v (fn_ir_vars fn)` by
       (simp[fn_ir_vars_def,MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     metis_tac[ac_fresh_vars_original_var]) >>
  `ALL_DISTINCT (MAP (\i. i.inst_id) xs)` by metis_tac[ALL_DISTINCT_DROP,MAP_DROP,Abbr `xs`] >>
  `ac_merge_cursor_laws xs (dfg_build_function fn) cs (ac_fresh_vars su fn) su0 shape pending` by
    (simp[Abbr `shape`,Abbr `pending`,Abbr `cs`] >> irule ac_merge_cursor_laws_scan >>
     gvs[ir_supply_extends_refl] >> metis_tac[]) >>
  `ac_merge_live (ac_fresh_vars su fn) (ac_merge_runtime fn bb off) shape pending 0 [] su0 p q` by
    fs[ac_merge_live_def,ac_merge_cursor_laws_def] >>
  `!i. MEM i xs ==> MEM i (fn_insts fn)` by
    (simp[Abbr `xs`,fn_insts_def,unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     metis_tac[MEM_DROP_IMP]) >>
  mp_tac (Q.INST [`X` |-> `ac_fresh_vars su fn`, `dfg` |-> `dfg_build_function fn`,
    `offset` |-> `off`, `supply` |-> `su`] ac_merge_suffix_event_prefix) >>
  impl_tac >- (simp[] >> metis_tac[]) >>
  disch_then (qspecl_then [`xs`,`0`,`[]`,`su0`,`p`,`q`] mp_tac) >>
  simp[] >> strip_tac >>
  suspend "assemble"
QED

Resume ac_block_event_prefix[assemble]:
  `off < LENGTH bb.bb_instructions /\ off < LENGTH bt.bb_instructions` by
    metis_tac[phi_prefix_length_lt_wf,Abbr `off`] >>
  `FST (ac_merge_insts cs [] su0 xs) = DROP off bt.bb_instructions` by
    metis_tac[Abbr `cs`,Abbr `xs`,Abbr `off`,pairTheory.FST] >>
  `gas_events_block fuel C owner bb (p with vs_inst_idx := off) =
    gas_events_block fuel C owner (bb with bb_instructions := xs) (p with vs_inst_idx := 0)` by
    (mp_tac (Q.SPECL [`xs`,`bb`,`p with vs_inst_idx := off`,`0`,`bb with bb_instructions := xs`] gas_events_block_drop_cursor) >> simp[]) >>
  `gas_events_block fuel D owner bt (q with vs_inst_idx := off) =
    gas_events_block fuel D owner (bb with bb_instructions := DROP off bt.bb_instructions) (q with vs_inst_idx := 0)` by
    (mp_tac (Q.INST [`C` |-> `D`] (Q.SPECL [`DROP off bt.bb_instructions`,`bt`,`q with vs_inst_idx := off`,`0`,`bb with bb_instructions := DROP off bt.bb_instructions`] gas_events_block_drop_cursor)) >> simp[]) >>
  qexists_tac `extra` >>
  conj_tac >- metis_tac[] >>
  mp_tac (Q.INST [`s` |-> `p`,`t` |-> `q`,`j` |-> `off`,`k` |-> `off`,`X` |-> `ac_fresh_vars su fn`] (INST_TYPE [alpha |-> ``:string # num``] ac_normal_raw_block)) >> gvs[Abbr `xs`]
QED
Finalise ac_block_event_prefix
