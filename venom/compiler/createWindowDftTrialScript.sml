Theory createWindowDftTrial
Ancestors
  ptrDiscipline o1PassContract unitMemInv venomInst venomState venomEffects
  venomExecSemantics contextRawReachable contextCodegenRel decodeAbortDefs
  dftGasInvMemoryRanges o1SafeUpto blockPrefixEquiv list finite_map pred_set
  venomCallOracleDefs vfmExecution words stackPlanGen staticLayoutDefs memSafeRun

(* Vyper's write effects: a creation writes all but memory and
   immutables. *)
Definition window_write_effects_def:
  window_write_effects op =
    if MEM op [CREATE; CREATE2] then all_effects DIFF {Eff_MEMORY; Eff_IMMUTABLES}
    else write_effects op
End

(* x must stay behind the skipped instructions: it reads a variable they
   define, or its effects conflict with theirs.  tv, tr and tw are their
   outputs, read effects and write effects. *)
Definition window_dependent_def:
  window_dependent tv tr tw x <=>
    ~DISJOINT tv (set (inst_uses x)) \/
    ~DISJOINT tw (read_effects x.inst_opcode UNION window_write_effects x.inst_opcode) \/
    ~DISJOINT tr (window_write_effects x.inst_opcode)
End

(* A terminator whose only successor is l. *)
Definition sole_successor_def:
  sole_successor x l <=>
    x.inst_opcode = JMP /\ x.inst_operands = [Label l] \/
    x.inst_opcode = JNZ /\ ?c. x.inst_operands = [c; Label l; Label l]
End

(* A PHI whose operand for the predecessor prev is a skipped output. *)
Definition window_phi_dependent_def:
  window_phi_dependent tv prev inst <=>
    ?v. resolve_phi prev inst.inst_operands = SOME (Var v) /\ v IN tv
End

(* The outputs of a block's PHI prefix, and of its dependent PHIs. *)
Definition phi_outputs_def:
  phi_outputs insts =
    set (FLAT (MAP (\i. i.inst_outputs) (TAKE (phi_prefix_length insts) insts)))
End

Definition window_phi_skipped_def:
  window_phi_skipped tv prev insts =
    set (FLAT (MAP (\i. i.inst_outputs)
      (FILTER (window_phi_dependent tv prev) (TAKE (phi_prefix_length insts) insts))))
End

(* eval_phis with the dependent PHIs left out: the rest read the entry
   state in parallel. *)
Definition window_eval_phis_def:
  window_eval_phis tv prev s [] = OK s /\
  window_eval_phis tv prev s (inst::rest) =
    if inst.inst_opcode <> PHI then OK s
    else if window_phi_dependent tv prev inst then window_eval_phis tv prev s rest
    else
      case eval_one_phi s inst of
        NONE => Error "phi evaluation failed"
      | SOME (out, v) =>
          case window_eval_phis tv prev s rest of
            OK s' => OK (update_var out v s')
          | err => err
End

(* The run DFT may schedule above the CREATE or CREATE2 at s, with the
   pointer ghosts, started from G0 and tn0, each step taken only from a
   state where cont holds.  The create is skipped and its output never
   read.  An instruction dependent on a skipped one is skipped too,
   unless it has no output and no effect (an ASSERT): DFT keeps
   everything after such an instruction behind it, so the window ends
   there.  Any other instruction is stepped; a step that redefines a
   skipped output frees that name.  The window follows a sole successor,
   skipping the PHIs that select a skipped output, and ends at any other
   terminator or at a step that is not OK. *)
Inductive create_window:
[~start:]
  (!cont fn PG s G0 tn0 bb c.
     lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb s.vs_inst_idx = SOME c /\
     MEM c.inst_opcode [CREATE; CREATE2] ==>
     create_window cont fn PG s G0 tn0
       (set c.inst_outputs) (read_effects c.inst_opcode)
       (window_write_effects c.inst_opcode)
       (DRESTRICT G0 (COMPL (set c.inst_outputs)))
       (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
       (s with vs_inst_idx := SUC s.vs_inst_idx))
[~skip:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x.
     create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     window_dependent tv tr tw x /\
     (x.inst_outputs <> [] \/ read_effects x.inst_opcode <> empty_effects \/
      window_write_effects x.inst_opcode <> empty_effects) ==>
     create_window cont fn PG s G0 tn0
       (tv UNION set x.inst_outputs)
       (tr UNION read_effects x.inst_opcode)
       (tw UNION window_write_effects x.inst_opcode)
       (DRESTRICT G (COMPL (set x.inst_outputs)))
       (tn with t_var := DRESTRICT tn.t_var (COMPL (set x.inst_outputs)))
       (w with vs_inst_idx := SUC w.vs_inst_idx))
[~step:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x w'.
     create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
     ~window_dependent tv tr tw x /\
     step_inst_base x w = OK w' ==>
     create_window cont fn PG s G0 tn0 (tv DIFF set x.inst_outputs) tr tw
       (step_prov PG G x w') (step_taint x w w' tn)
       (w' with vs_inst_idx := SUC w.vs_inst_idx))
[~succ:]
  (!cont fn PG s G0 tn0 tv tr tw G tn w bb x l bb' w1 skipped tn'.
     create_window cont fn PG s G0 tn0 tv tr tw G tn w /\ cont G tn fn w /\
     lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
     get_instruction bb w.vs_inst_idx = SOME x /\
     sole_successor x l /\ lookup_block l fn.fn_blocks = SOME bb' /\
     window_eval_phis tv w.vs_current_bb (jump_to l w) bb'.bb_instructions = OK w1 /\
     skipped = window_phi_skipped tv w.vs_current_bb bb'.bb_instructions /\
     tn' = entry_taint_vars fn (jump_to l w) tn ==>
     create_window cont fn PG s G0 tn0
       ((tv DIFF phi_outputs bb'.bb_instructions) UNION skipped) tr tw
       (DRESTRICT (entry_prov fn (jump_to l w) G) (COMPL skipped))
       (tn' with t_var := DRESTRICT tn'.t_var (COMPL skipped))
       (w1 with vs_inst_idx := phi_prefix_length bb'.bb_instructions))
End

(* Q holds at every instruction the window of the create at s steps. *)
Definition create_window_ok_def:
  create_window_ok Q cont fn PG G0 tn0 s <=>
    !tv tr tw G tn w bb x.
      create_window cont fn PG s G0 tn0 tv tr tw G tn w /\
      lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent tv tr tw x ==>
      Q G tn fn x w
End

(* Every reachable create inside the cut has its window, stopped as
   ptr_discipline is at decode_stop: what it steps meets the memory fact
   M and the pointer facts at lo, with the create's own ghosts. *)
Definition create_windows_ok_def:
  create_windows_ok cut M lo ctx vs <=>
    !stk PG G tn fn inst s.
      frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
        vs ctx stk PG G tn fn inst s /\
      cut s /\ MEM inst.inst_opcode [CREATE; CREATE2] ==>
      create_window_ok
        (\G tn fn x w. M ctx fn x w /\
           (ptr_state_ok lo G tn fn x w \/ decode_stop G tn fn w))
        (\G tn fn w. ~decode_stop G tn fn w)
        fn PG G tn s
End

Definition o1_lowered_windows_def:
  o1_lowered_windows C vs <=>
    ?eom. max_live_eom C = SOME eom /\
      mem_inv (\ctx fn inst s.
                 MEM inst.inst_opcode [CREATE; CREATE2] ==>
                 !PG G0 tn0.
                   create_window_ok (\G tn fn x w. lowered_mem_fact eom ctx fn x w)
                     (\G tn fn w. T) fn PG G0 tn0 s) C vs
End

Theorem o1_lowered_windows_at:
  o1_lowered_windows C initial /\ max_live_eom C = SOME eom /\
  raw_reachable initial C fn c s /\ MEM c.inst_opcode [CREATE; CREATE2] ==>
  !PG G0 tn0.
    create_window_ok (\G tn fn x w. lowered_mem_fact eom C fn x w)
      (\G tn fn w. T) fn PG G0 tn0 s
Proof
  strip_tac >> gvs[o1_lowered_windows_def, mem_inv_raw_reachable] >>
  first_x_assum (qspecl_then [`fn`, `c`, `s`] mp_tac) >> simp[]
QED

Triviality create_window_after_first_step:
  create_window_ok Q (\G tn fn w. T) fn PG G0 tn0 s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME c /\
  get_instruction bb (SUC s.vs_inst_idx) = SOME x /\
  get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME y /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
  ~is_terminator y.inst_opcode /\ ~is_pseudo y.inst_opcode /\
  ~window_dependent (set c.inst_outputs) (read_effects c.inst_opcode)
     (window_write_effects c.inst_opcode) x /\
  ~window_dependent (set c.inst_outputs DIFF set x.inst_outputs)
     (read_effects c.inst_opcode) (window_write_effects c.inst_opcode) y /\
  u = s with vs_inst_idx := SUC s.vs_inst_idx /\
  step_inst_base x u = OK v /\ v.vs_current_bb = s.vs_current_bb /\
  w = v with vs_inst_idx := SUC u.vs_inst_idx ==>
  ?G tn. Q G tn fn y w
Proof
  strip_tac >> rpt (qpat_x_assum `_ = _ with vs_inst_idx := _` SUBST_ALL_TAC) >>
  `create_window (\G tn fn w. T) fn PG s G0 tn0
     (set c.inst_outputs) (read_effects c.inst_opcode)
     (window_write_effects c.inst_opcode)
     (DRESTRICT G0 (COMPL (set c.inst_outputs)))
     (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))
     (s with vs_inst_idx := SUC s.vs_inst_idx)` by
    (irule (cj 1 create_window_rules) >> simp[] >> qexists_tac `bb` >> simp[]) >>
  drule (cj 3 create_window_rules) >>
  disch_then (qspecl_then [`bb`, `x`, `v`] mp_tac) >> simp[] >>
  strip_tac >> fs[create_window_ok_def] >>
  qpat_x_assum `!tv tr tw G tn w bb x. _`
    (qspecl_then [`set c.inst_outputs DIFF set x.inst_outputs`,
      `read_effects c.inst_opcode`, `window_write_effects c.inst_opcode`,
      `step_prov PG (DRESTRICT G0 (COMPL (set c.inst_outputs))) x v`,
      `step_taint x (s with vs_inst_idx := SUC s.vs_inst_idx) v
        (tn0 with t_var := DRESTRICT tn0.t_var (COMPL (set c.inst_outputs)))`,
      `v with vs_inst_idx := SUC (SUC s.vs_inst_idx)`, `bb`, `y`] mp_tac) >>
  simp[] >> metis_tac[]
QED

(* The observed schedule presents the same MLOAD after its ASSIGN. *)
Theorem c2_hoisted_index_lowered_mem_fact:
  o1_lowered_windows C initial /\ max_live_eom C = SOME eom /\
  c = mk_inst cid CREATE [Var "123"; Var "39"; Var "40"] ["41"] /\
  x = mk_inst xid ASSIGN [Var "18"] ["124"] /\
  read = mk_inst rid MLOAD [Var "124"] ["42"] /\
  raw_reachable initial C fn c s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME c /\
  get_instruction bb (SUC s.vs_inst_idx) = SOME x /\
  get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME read /\
  lookup_var "18" s = SOME off /\
  w = (update_var "124" off s) with vs_inst_idx := SUC (SUC s.vs_inst_idx) /\
  ~mem_check_exempt fn read w /\
  lookup_var "124" t = SOME off /\ t.vs_memory = s.vs_memory /\
  t.vs_initial_fmp = s.vs_initial_fmp /\ P t.vs_requests ==>
  P t.vs_requests /\ lowered_mem_fact eom C' fn' read t
Proof
  strip_tac >>
  `MEM c.inst_opcode [CREATE; CREATE2]` by simp[mk_inst_def] >>
  drule_all_then (qspecl_then [`PG`, `G0`, `tn0`] assume_tac)
    o1_lowered_windows_at >>
  `lowered_mem_fact eom C fn read w` by
    (mp_tac (Q.INST [`u` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`,
                    `v` |-> `(update_var "124" off s) with
                              vs_inst_idx := SUC s.vs_inst_idx`,
                    `Q` |-> `\G tn fn inst st. lowered_mem_fact eom C fn inst st`,
                    `x` |-> `x`, `y` |-> `read`, `c` |-> `c`, `s` |-> `s`,
                    `w` |-> `w`, `bb` |-> `bb`, `fn` |-> `fn`,
                    `PG` |-> `PG`, `G0` |-> `G0`, `tn0` |-> `tn0`]
          create_window_after_first_step) >>
     gs[mk_inst_def, is_terminator_def, is_pseudo_def, window_dependent_def,
        window_write_effects_def, inst_uses_def, operand_vars_def, operand_var_def,
        read_effects_def, write_effects_def, empty_effects_def, all_effects_def,
        DISJOINT_DEF, EXTENSION, step_inst_base_def, eval_operand_def,
        lookup_var_def, update_var_def]) >>
  `inst_mem_ranges read w = inst_mem_ranges read t` by
    (irule inv_non_dret_ranges_cong >>
     gs[mk_inst_def, eval_operand_def, lookup_var_def, update_var_def,
        FLOOKUP_UPDATE]) >>
  gs[lowered_mem_fact_def, lowered_mem_ok_def, mem_check_exempt_def,
     update_var_def]
QED

Theorem static_create_stops:
  MEM c.inst_opcode [CREATE; CREATE2] /\ s.vs_call_ctx.cc_static /\
  IS_SOME (eval_operands c.inst_operands s) ==>
  step_inst_base c s = Abort ExHalt_abort (halt_state (set_returndata [] s))
Proof
  simp[] >> strip_tac >> gvs[step_inst_base_def]
QED

Theorem one_window_gas_crosses_cut:
  g = mk_inst gid GAS [] ["gas"] /\ s.vs_gas_readings = [value] /\
  step_inst_base g s = OK t ==>
  gas_cut 1 s s /\ ~gas_cut 1 s t /\ lookup_var "gas" t = SOME value
Proof
  strip_tac >> gvs[mk_inst_def, step_inst_base_def, exec_gas_def, gas_cut_def,
    lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem gas_changes_window_read_range:
  g = mk_inst gid GAS [] ["gas"] /\ read = mk_inst rid MLOAD [Var "gas"] ["v"] /\
  step_inst_base g (s with vs_gas_readings := [0w]) = OK lo /\
  step_inst_base g (s with vs_gas_readings := [64w]) = OK hi ==>
  inst_mem_ranges read lo = [(0,32)] /\ inst_mem_ranges read hi = [(64,32)]
Proof
  strip_tac >> gvs[mk_inst_def, step_inst_base_def, exec_gas_def,
    inst_mem_ranges_def, source_memory_read_ranges_def,
    codegenRelTheory.source_memory_write_ranges_def, eval_operand_def,
    lookup_var_def, update_var_def, FLOOKUP_UPDATE, dimword_def]
QED

Theorem gas_changes_window_read_fact:
  g = mk_inst gid GAS [] ["gas"] /\ read = mk_inst rid MLOAD [Var "gas"] ["v"] /\
  s.vs_initial_fmp = 128w /\
  step_inst_base g (s with vs_gas_readings := [0w]) = OK lo /\
  step_inst_base g (s with vs_gas_readings := [64w]) = OK hi /\
  ~mem_check_exempt fn read hi ==>
  lowered_mem_fact 32 C fn read lo /\ ~lowered_mem_fact 32 C fn read hi
Proof
  strip_tac >> drule_all_then strip_assume_tac gas_changes_window_read_range >>
  gvs[mk_inst_def, step_inst_base_def, exec_gas_def, update_var_def,
      lowered_mem_fact_def, lowered_mem_ok_def, mem_check_exempt_def, dimword_def]
QED

(* The two traces start immediately after their corresponding EXTCODECOPY. *)
Theorem c2_crossing_states_agree:
  source.vs_memory = target.vs_memory /\
  source.vs_initial_fmp = target.vs_initial_fmp /\
  lookup_var "18" source = SOME off /\ lookup_var "18" target = SOME off /\
  s = (update_var "123" 0w
         (update_var "40" sz (update_var "122" code_len (update_var "121" 11w
           (update_var "39" addr_val (update_var "120" buf_start (update_var "119" 21w source)))))))
       with vs_inst_idx := source_idx /\
  t = (update_var "124" off target) with vs_inst_idx := target_idx ==>
  lookup_var "18" s = SOME off /\ lookup_var "124" t = SOME off /\
  t.vs_memory = s.vs_memory /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  strip_tac >> gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem create_request_omits_forwarded_gas:
  (venom_create_request s value offset sz salt_arg).cr_gas = NONE /\
  memory_expansion_cost 32 96 = 6 /\
  (640 - 640 DIV 64 : num) = 630 /\
  (640 - (6 + 3) - (640 - (6 + 3)) DIV 64 : num) = 622
Proof
  simp[venom_create_request_def] >> EVAL_TAC
QED

Theorem gas_read_falsifies_window_row:
  c = mk_inst cid CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"] /\
  g = mk_inst gid GAS [] ["gas"] /\ read = mk_inst rid MLOAD [Var "gas"] ["v"] /\
  max_live_eom C = SOME 32 /\ raw_reachable initial C fn c s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME c /\
  get_instruction bb (SUC s.vs_inst_idx) = SOME g /\
  get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME read /\
  s.vs_gas_readings = [64w] /\ s.vs_initial_fmp = 128w /\
  w = (update_var "gas" 64w s) with <|vs_gas_readings := [];
    vs_inst_idx := SUC (SUC s.vs_inst_idx)|> /\
  ~mem_check_exempt fn read w ==>
  ~o1_lowered_windows C initial
Proof
  strip_tac >> strip_tac >>
  `MEM c.inst_opcode [CREATE; CREATE2]` by simp[mk_inst_def] >>
  drule_all_then (qspecl_then [`PG`, `G0`, `tn0`] assume_tac)
    o1_lowered_windows_at >>
  `lowered_mem_fact 32 C fn read w` by
    (mp_tac (Q.INST [`u` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`,
                    `v` |-> `(update_var "gas" 64w s) with
                         <|vs_gas_readings := []; vs_inst_idx := SUC s.vs_inst_idx|>`,
                    `Q` |-> `\G tn fn inst st. lowered_mem_fact 32 C fn inst st`,
                    `x` |-> `g`, `y` |-> `read`, `c` |-> `c`, `s` |-> `s`,
                    `w` |-> `w`, `bb` |-> `bb`, `fn` |-> `fn`,
                    `PG` |-> `PG`, `G0` |-> `G0`, `tn0` |-> `tn0`]
          create_window_after_first_step) >>
     gs[mk_inst_def, is_terminator_def, is_pseudo_def, window_dependent_def,
        window_write_effects_def, inst_uses_def, operand_vars_def, operand_var_def,
        read_effects_def, write_effects_def, empty_effects_def, all_effects_def,
        DISJOINT_DEF, EXTENSION, step_inst_base_def, exec_gas_def, update_var_def]) >>
  gvs[mk_inst_def, update_var_def, lowered_mem_fact_def, lowered_mem_ok_def,
      mem_check_exempt_def, inst_mem_ranges_def, source_memory_read_ranges_def,
      codegenRelTheory.source_memory_write_ranges_def, eval_operand_def,
      lookup_var_def, FLOOKUP_UPDATE, dimword_def]
QED

Definition gas_trial_block_def:
  gas_trial_block = <|bb_label := "entry"; bb_instructions :=
    [mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"];
     mk_inst 1 GAS [] ["gas"];
     mk_inst 2 MLOAD [Var "gas"] ["v"];
     mk_inst 3 STOP [] []]|>
End

Definition gas_trial_fn_def:
  gas_trial_fn = (mk_raw_function "entry" [gas_trial_block]) with fn_eom := SOME 32
End

Definition gas_trial_ctx_def:
  gas_trial_ctx = mk_venom_context [gas_trial_fn] (SOME "entry")
End

Triviality gas_trial_reachability:
  !vs C fn inst s. raw_reachable vs C fn inst s ==>
    C = gas_trial_ctx /\ vs.vs_outcomes = [] ==>
    fn = gas_trial_fn /\ inst = mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"] /\
    s = vs with <|vs_prev_bb := NONE; vs_current_bb := "entry"; vs_inst_idx := 0|>
Proof
  ho_match_mp_tac raw_reachable_ind >>
  simp[gas_trial_ctx_def, gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def,
       mk_venom_context_def, lookup_function_def, FIND_thm, fn_entry_label_def, entry_block_def,
       enters_block_def, active_inst_def, lookup_block_def, eval_phis_def,
       phi_prefix_length_def, mk_inst_def, step_inst_non_invoke] >>
  rpt strip_tac >> gvs[step_inst_non_invoke, step_inst_base_def, exec_create_def, is_terminator_def,
                      eval_operands_def, eval_operand_def]
QED

Triviality gas_trial_zero_window:
  !cont fn PG s G0 tn0 tv tr tw G tn w.
    create_window cont fn PG s G0 tn0 tv tr tw G tn w ==>
    fn = gas_trial_fn /\ s.vs_inst_idx = 0 /\ s.vs_gas_readings = [0w] ==>
    w.vs_current_bb = "entry" /\
    (w.vs_inst_idx = 1 /\ w.vs_gas_readings = [0w] /\ tv = {"created"} /\
       tr = read_effects CREATE /\ tw = window_write_effects CREATE \/
     w.vs_inst_idx = 2 /\ lookup_var "gas" w = SOME 0w \/ w.vs_inst_idx = 3)
Proof
  ho_match_mp_tac create_window_ind >>
  simp[gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def, lookup_block_def, FIND_thm] >>
  rpt strip_tac >>
  gvs[get_instruction_def, mk_inst_def, is_terminator_def, sole_successor_def] >>
  gvs[window_dependent_def, inst_uses_def, operand_vars_def, operand_var_def,
      window_write_effects_def, read_effects_def, write_effects_def, all_effects_def,
      empty_effects_def, DISJOINT_DEF] >>
  gvs[step_inst_base_def, exec_gas_def, exec_read1_def,
      eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

Theorem o1_lowered_windows_not_invariant_under_gas_readings:
  vs.vs_outcomes = [] /\ vs.vs_initial_fmp = 128w ==>
  o1_lowered_windows gas_trial_ctx (vs with vs_gas_readings := [0w]) /\
  ~o1_lowered_windows gas_trial_ctx (vs with vs_gas_readings := [64w])
Proof
  strip_tac >>
  `max_live_eom gas_trial_ctx = SOME 32` by
    EVAL_TAC >>
  conj_tac
  >- (simp[o1_lowered_windows_def, mem_inv_raw_reachable] >> conj_tac
      >- (map_every qexists_tac [`"entry"`, `gas_trial_fn`, `"entry"`] >> EVAL_TAC) >>
      rpt gen_tac >> strip_tac >>
      drule gas_trial_reachability >> simp[] >> strip_tac >>
      rpt gen_tac >> simp[create_window_ok_def] >> rpt strip_tac >>
      drule gas_trial_zero_window >> simp[] >> strip_tac >>
      gvs[gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def, lookup_block_def,
          FIND_thm, get_instruction_def, mk_inst_def, is_terminator_def, lowered_mem_fact_def,
          lowered_mem_ok_def, inst_mem_ranges_def, source_memory_read_ranges_def,
          codegenRelTheory.source_memory_write_ranges_def, eval_operand_def]) >>
  qmatch_goalsub_abbrev_tac `o1_lowered_windows _ vs_hi` >>
  qabbrev_tac `s = vs_hi with <|vs_prev_bb := NONE; vs_current_bb := "entry";
                               vs_inst_idx := 0|>` >>
  `raw_reachable vs_hi gas_trial_ctx gas_trial_fn
    (mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"]) s` by
    (irule (cj 1 raw_reachable_rules) >>
     simp[Abbr `s`, enters_block_def, active_inst_def, gas_trial_ctx_def,
          gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def, mk_venom_context_def,
          lookup_function_def, lookup_block_def, FIND_thm, fn_entry_label_def, entry_block_def,
          mk_inst_def, eval_phis_def, phi_prefix_length_def]) >>
  mp_tac (Q.INST [`cid` |-> `0`, `gid` |-> `1`, `rid` |-> `2`,
    `bb` |-> `gas_trial_block`, `fn` |-> `gas_trial_fn`, `C` |-> `gas_trial_ctx`,
    `initial` |-> `vs_hi`, `s` |-> `s`,
    `c` |-> `mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"]`,
    `g` |-> `mk_inst 1 GAS [] ["gas"]`, `read` |-> `mk_inst 2 MLOAD [Var "gas"] ["v"]`,
    `w` |-> `(update_var "gas" 64w s) with <|vs_gas_readings := []; vs_inst_idx := 2|>`]
    gas_read_falsifies_window_row) >>
  impl_tac >- (
    simp[Abbr `s`, Abbr `vs_hi`, gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def,
         lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def, update_var_def,
         mem_check_exempt_def, in_revert_forward_def, decode_read_at_def,
         decode_abort_prefix_at_def, read_window_anchored_def] >>
    conj_tac
    >- simp[revert_forward_at_def, revert_forward_pair_def, get_instruction_def] >>
    rpt strip_tac >> Cases_on `m = 3` >> gvs[] >>
    Cases_on `2 < m` >> Cases_on `m < 4` >> gvs[]) >> simp[]
QED
