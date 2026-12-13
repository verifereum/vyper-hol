Theory createWindowDftTrial
Ancestors
  ptrDiscipline o1PassContract unitMemInv venomInst venomState venomEffects
  venomExecSemantics contextRawReachable contextCodegenRel decodeAbortDefs
  dftGasInvMemoryRanges o1SafeUpto blockPrefixEquiv list finite_map pred_set
  venomCallOracleDefs vfmExecution words stackPlanGen staticLayoutDefs memSafeRun
  dftGasInvFlexibleTrace dftGasInvPrefixReach dftGasInvPrefixRun dftGasInvTerminalReach
  dftGasOracleDefs dftGasToListReplay dftGasOracleToList instIdxIndep venomWf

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
    !rs tv tr tw G tn w bb x.
      create_window cont fn PG (s with vs_gas_readings := rs) G0 tn0
        tv tr tw G tn w /\
      lookup_block w.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb w.vs_inst_idx = SOME x /\
      ~is_terminator x.inst_opcode /\ ~is_pseudo x.inst_opcode /\
      ~window_dependent tv tr tw x ==>
      Q G tn fn x w
End

(* Every reachable create inside the cut has its window, stopped as
   ptr_discipline is at decode_stop: what it steps meets the memory fact
   M and the pointer facts at lo, with the create's own ghosts.
   The cut tests the create's state only. *)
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

Theorem create_window_ok_gas_readings:
  create_window_ok Q cont fn PG G0 tn0 (s with vs_gas_readings := rs) <=>
  create_window_ok Q cont fn PG G0 tn0 s
Proof
  simp[create_window_ok_def]
QED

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
  qpat_x_assum `!rs tv tr tw G tn w bb x. _`
    (qspecl_then [`s.vs_gas_readings`, `set c.inst_outputs DIFF set x.inst_outputs`,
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
  s.vs_initial_fmp = 128w /\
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
    (qabbrev_tac `a = s with vs_gas_readings := [64w]` >>
     mp_tac (Q.INST [`u` |-> `a with vs_inst_idx := SUC s.vs_inst_idx`,
                    `v` |-> `(update_var "gas" 64w a) with
                         <|vs_gas_readings := []; vs_inst_idx := SUC s.vs_inst_idx|>`,
                    `Q` |-> `\G tn fn inst st. lowered_mem_fact 32 C fn inst st`,
                    `x` |-> `g`, `y` |-> `read`, `c` |-> `c`, `s` |-> `a`,
                    `w` |-> `w`, `bb` |-> `bb`, `fn` |-> `fn`,
                    `PG` |-> `PG`, `G0` |-> `G0`, `tn0` |-> `tn0`]
          create_window_after_first_step) >>
     gs[Abbr `a`, create_window_ok_gas_readings,
        mk_inst_def, is_terminator_def, is_pseudo_def, window_dependent_def,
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

Theorem o1_lowered_windows_unguarded_gas_read_is_unsafe:
  vs.vs_initial_fmp = 128w ==>
  ~o1_lowered_windows gas_trial_ctx (vs with vs_gas_readings := rs)
Proof
  strip_tac >>
  `max_live_eom gas_trial_ctx = SOME 32` by EVAL_TAC >>
  qmatch_goalsub_abbrev_tac `o1_lowered_windows _ initial` >>
  qabbrev_tac `s = initial with <|vs_prev_bb := NONE; vs_current_bb := "entry";
                               vs_inst_idx := 0|>` >>
  `raw_reachable initial gas_trial_ctx gas_trial_fn
    (mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"]) s` by
    (irule (cj 1 raw_reachable_rules) >>
     simp[Abbr `s`, enters_block_def, active_inst_def, gas_trial_ctx_def,
          gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def, mk_venom_context_def,
          lookup_function_def, lookup_block_def, FIND_thm, fn_entry_label_def, entry_block_def,
          mk_inst_def, eval_phis_def, phi_prefix_length_def]) >>
  mp_tac (Q.INST [`cid` |-> `0`, `gid` |-> `1`, `rid` |-> `2`,
    `bb` |-> `gas_trial_block`, `fn` |-> `gas_trial_fn`, `C` |-> `gas_trial_ctx`,
    `initial` |-> `initial`, `s` |-> `s`,
    `c` |-> `mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"]`,
    `g` |-> `mk_inst 1 GAS [] ["gas"]`, `read` |-> `mk_inst 2 MLOAD [Var "gas"] ["v"]`,
    `w` |-> `(update_var "gas" 64w s) with <|vs_gas_readings := []; vs_inst_idx := 2|>`]
    gas_read_falsifies_window_row) >>
  impl_tac >- (
    simp[Abbr `s`, Abbr `initial`, gas_trial_fn_def, gas_trial_block_def, mk_raw_function_def,
         lookup_block_def, FIND_thm, get_instruction_def, mk_inst_def, update_var_def,
         mem_check_exempt_def, in_revert_forward_def, decode_read_at_def,
         decode_abort_prefix_at_def, read_window_anchored_def] >>
    conj_tac
    >- simp[revert_forward_at_def, revert_forward_pair_def, get_instruction_def] >>
    rpt strip_tac >> Cases_on `m = 3` >> gvs[] >>
    Cases_on `2 < m` >> Cases_on `m < 4` >> gvs[]) >> simp[]
QED

Triviality event_step_from_readings:
  i.inst_opcode <> INVOKE /\ ev_step orc p d fuel C i s = OK u ==>
  step_inst_base i (s with vs_gas_readings :=
    MAP (\j. orc (p,d,j.inst_id))
      (FILTER (\j. j.inst_opcode = GAS) [i]) ++ rest) =
    OK (u with vs_gas_readings := rest)
Proof
  Cases_on `i.inst_opcode = GAS`
  >- (simp[ev_step_def, step_inst_base_def, ev_gas_def, exec_gas_def] >>
      Cases_on `i.inst_outputs` >> simp[] >>
      Cases_on `t` >> simp[update_var_def]) >>
  simp[ev_step_def] >> strip_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `ws` |-> `rest`] replay_base_non_gas) >>
  gvs[]
QED

(* A surviving same-block prefix has exactly the scheduled GAS keys.
   The source index counts the skipped create. The target index does not. *)
Triviality window_follow_oracle_trace:
  !xs t u pre G tn.
    inv_ev_ftrace orc p d C xs t u /\
    bb.bb_instructions = pre ++ xs ++ post /\
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_pseudo i.inst_opcode /\
                 ~window_dependent tv tr tw i /\ DISJOINT tv (set i.inst_outputs)) xs /\
    create_window (\G tn fn w. T) fn PG origin G0 tn0 tv tr tw G tn
      (t with <|vs_inst_idx := LENGTH pre;
        vs_gas_readings := MAP (\i. orc (p,d,i.inst_id))
          (FILTER (\i. i.inst_opcode = GAS) xs) ++ rest|>) ==>
    ?G' tn'. create_window (\G tn fn w. T) fn PG origin G0 tn0 tv tr tw G' tn'
      (u with <|vs_inst_idx := LENGTH pre + LENGTH xs; vs_gas_readings := rest|>)
Proof
  Induct >> simp[inv_ev_ftrace_def] >> rpt gen_tac >> strip_tac
  >- (qexistsl [`G`, `tn`] >> simp[]) >>
  drule_all_then (qspec_then `MAP (\i. orc (p,d,i.inst_id))
      (FILTER (\i. i.inst_opcode = GAS) xs) ++ rest` assume_tac)
    event_step_from_readings >>
  drule_all_then assume_tac ev_step_nonterm_current_bb >>
  rename1 `ev_step _ _ _ _ _ h t = OK v` >>
  qabbrev_tac `gs = MAP (\i. orc (p,d,i.inst_id))
    (FILTER (\i. i.inst_opcode = GAS) xs) ++ rest` >>
  qabbrev_tac `w = t with <|vs_inst_idx := LENGTH pre;
    vs_gas_readings := if h.inst_opcode = GAS then orc (p,d,h.inst_id)::gs else gs|>` >>
  qabbrev_tac `v' = v with <|vs_inst_idx := LENGTH pre; vs_gas_readings := gs|>` >>
  `step_inst_base h w = OK v'` by
    (mp_tac (Q.SPECL [`h`, `t with vs_gas_readings := if h.inst_opcode = GAS
             then orc (p:(num#num) list,d:num,h.inst_id)::gs else gs`, `LENGTH (pre:instruction list)`]
          step_inst_inst_idx_indep) >>
     Cases_on `h.inst_opcode = GAS` >>
     gvs[Abbr `w`, Abbr `v'`, exec_result_map_def]) >>
  `tv DIFF set h.inst_outputs = tv` by
    (fs[DISJOINT_ALT] >> simp[EXTENSION] >> metis_tac[]) >>
  `create_window (\G tn fn w. T) fn PG origin G0 tn0 tv tr tw
     (step_prov PG G h v') (step_taint h w v' tn)
     (v' with vs_inst_idx := SUC (LENGTH pre))` by
    (`create_window (\G tn fn w. T) fn PG origin G0 tn0 tv tr tw G tn w` by
       (Cases_on `h.inst_opcode = GAS` >> gvs[Abbr `w`, Abbr `gs`]) >>
     drule (cj 3 create_window_rules) >>
     disch_then (qspecl_then [`bb`, `h`, `v'`] mp_tac) >>
     simp[] >>
     `w.vs_inst_idx = LENGTH pre /\ lookup_block w.vs_current_bb fn.fn_blocks = SOME bb` by
       simp[Abbr `w`] >>
     simp[get_instruction_def, EL_APPEND_EQN]) >>
  `(v' with vs_inst_idx := SUC (LENGTH pre)) =
     v with <|vs_inst_idx := SUC (LENGTH pre); vs_gas_readings := gs|>` by
    simp[Abbr `v'`, venom_state_component_equality] >>
  first_x_assum (qspecl_then [`v with vs_inst_idx := SUC t.vs_inst_idx`,
    `u`, `pre ++ [h]`, `step_prov PG G h v'`, `step_taint h w v' tn`] mp_tac) >>
  fs[Abbr `gs`, APPEND_ASSOC, arithmeticTheory.ADD1]
QED

Theorem same_block_hoisted_read_from_window:
  bb.bb_instructions = (pre ++ [c]) ++ xs ++ read::post /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  s.vs_inst_idx = LENGTH pre /\
  MEM c.inst_opcode [CREATE; CREATE2] /\
  raw_reachable initial C fn c s /\
  o1_lowered_windows C initial /\ max_live_eom C = SOME eom /\
  tv = set c.inst_outputs /\ tr = read_effects c.inst_opcode /\
  tw = window_write_effects c.inst_opcode /\
  EVERY (\i. i.inst_opcode <> INVOKE /\ ~is_pseudo i.inst_opcode /\
               ~window_dependent tv tr tw i /\ DISJOINT tv (set i.inst_outputs)) xs /\
  read.inst_opcode = MLOAD /\ ~window_dependent tv tr tw read /\
  inv_ev_ftrace orc p d C' xs s t /\
  w = t with <|vs_inst_idx := SUC (LENGTH pre) + LENGTH xs; vs_gas_readings := []|> /\
  ~mem_check_exempt fn read w /\ P t.vs_requests ==>
  (!op. MEM op read.inst_operands ==> eval_operand op w = eval_operand op t) /\
  w.vs_memory = t.vs_memory /\ w.vs_initial_fmp = t.vs_initial_fmp /\
  lowered_mem_fact eom C' fn' read t
Proof
  strip_tac >>
  drule_all_then (qspecl_then [`PG`, `G0`, `tn0`] assume_tac)
    o1_lowered_windows_at >>
  qabbrev_tac `rs = MAP (\i. orc (p,d,i.inst_id)) (FILTER (\i. i.inst_opcode = GAS) xs)` >>
  qabbrev_tac `origin = s with vs_gas_readings := rs` >>
  `create_window (\G tn fn w. T) fn PG origin G0 tn0 tv tr tw
     (DRESTRICT G0 (COMPL tv))
     (tn0 with t_var := DRESTRICT tn0.t_var (COMPL tv))
     (s with <|vs_inst_idx := LENGTH (pre ++ [c]); vs_gas_readings := rs|>)` by
    (mp_tac (Q.SPECL [`(\G tn fn w. T):(string |-> num # num) ->
         taint -> ir_function -> venom_state -> bool`, `fn`, `PG`, `origin`,
         `G0`, `tn0`, `bb`, `c`] (cj 1 create_window_rules)) >>
     simp[Abbr `origin`, get_instruction_def, EL_APPEND_EQN, arithmeticTheory.ADD1]) >>
  mp_tac (Q.SPECL [`xs`, `s`, `t`, `pre ++ [c]`,
    `DRESTRICT G0 (COMPL tv)`, `tn0 with t_var := DRESTRICT tn0.t_var (COMPL tv)`]
    (Q.INST [`rest` |-> `[]:bytes32 list`, `post` |-> `read::post`,
             `C` |-> `C'`] window_follow_oracle_trace)) >>
  simp[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME
       ``Abbrev (rs = MAP (\i. orc (p:(num#num) list,d:num,i.inst_id))
         (FILTER (\i. i.inst_opcode = GAS) xs))``)),
       Abbr `origin`, arithmeticTheory.ADD1] >>
  impl_tac
  >- gvs[arithmeticTheory.ADD1] >>
  strip_tac >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[inv_ev_ftrace_current_bb] >>
  `lowered_mem_fact eom C fn read w` by
    (qpat_assum `create_window_ok _ _ _ _ _ _ _` (mp_tac o
       Q.SPECL [`rs`, `tv`, `tr`, `tw`, `G'`, `tn'`, `w`, `bb`, `read`] o
       PURE_REWRITE_RULE [create_window_ok_def]) >>
     simp[get_instruction_def, EL_APPEND_EQN, is_pseudo_def,
          is_terminator_def, arithmeticTheory.ADD1]) >>
  `!op. eval_operand op w = eval_operand op t` by
    (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  `inst_mem_ranges read w = inst_mem_ranges read t` by
    (irule inv_non_dret_ranges_cong >> simp[]) >>
  conj_tac >- (Cases >> simp[eval_operand_def, lookup_var_def]) >>
  gvs[lowered_mem_fact_def, lowered_mem_ok_def, mem_check_exempt_def,
      eval_operand_def, lookup_var_def]
QED

Theorem guarded_hoisted_gas_read:
  c = mk_inst cid CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"] /\
  g = mk_inst gid GAS [] ["gas"] /\
  cmp = mk_inst bid LT [Var "gas"; Lit 33w] ["ok"] /\
  chk = mk_inst aid ASSERT [Var "ok"] [] /\
  read = mk_inst rid MLOAD [Var "gas"] ["v"] /\
  bb.bb_instructions = [c; g; cmp; chk; read; mk_inst zid STOP [] []] /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ s.vs_inst_idx = 0 /\
  raw_reachable initial C fn c s /\
  o1_lowered_windows C initial /\ max_live_eom C = SOME eom /\
  inv_ev_ftrace orc p d C' [g; cmp; chk] s t /\ P t.vs_requests ==>
  lowered_mem_fact eom C' fn' read t
Proof
  strip_tac >>
  `lookup_block t.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[inv_ev_ftrace_current_bb] >>
  `!m. ~read_window_anchored bb.bb_instructions 4 m` by
    (gen_tac >> CCONTR_TAC >> gvs[read_window_anchored_def] >>
     `m = 5` by decide_tac >> gvs[mk_inst_def]) >>
  `~mem_check_exempt fn read
     (t with <|vs_inst_idx := 4; vs_gas_readings := []|>)` by
    simp[mem_check_exempt_def, in_revert_forward_def, revert_forward_at_def,
         revert_forward_pair_def, decode_read_at_def, decode_abort_prefix_at_def,
         get_instruction_def, mk_inst_def] >>
  mp_tac (Q.INST [`pre` |-> `[]:instruction list`,
    `xs` |-> `[g; cmp; chk]`, `post` |-> `[mk_inst zid STOP [] []]`,
    `tv` |-> `set c.inst_outputs`, `tr` |-> `read_effects c.inst_opcode`,
    `tw` |-> `window_write_effects c.inst_opcode`,
    `w` |-> `t with <|vs_inst_idx := 4; vs_gas_readings := []|>`]
    same_block_hoisted_read_from_window) >>
  impl_tac >- (
    simp[mk_inst_def, is_pseudo_def, window_dependent_def,
         inst_uses_def, operand_vars_def, operand_var_def] >>
    simp[window_write_effects_def, read_effects_def, write_effects_def, empty_effects_def] >>
    simp[all_effects_def, IN_DISJOINT]) >>
  simp[]
QED

(* At the stopped-result arm of focus_packet_coverage_for, the packet
   already includes the actual source events. This implication uses no
   property of the selected target read. *)
Theorem stopped_create_cut_coverage:
  n <= LENGTH events /\ Ecut = events ++ missed /\
  LENGTH Mcut = LENGTH Ecut /\ sites = Ecut ++ later ==>
  n <= LENGTH Mcut /\ TAKE n events <<= sites
Proof
  strip_tac >> conj_tac >- (gvs[] >> decide_tac) >>
  irule rich_listTheory.IS_PREFIX_TRANS >> qexists_tac `events` >>
  conj_tac
  >- (simp[rich_listTheory.IS_PREFIX_APPEND] >> qexists_tac `missed ++ later` >>
      simp[APPEND_ASSOC]) >>
  simp[rich_listTheory.IS_PREFIX_EQ_TAKE] >> qexists_tac `n` >> simp[]
QED

(* In the continuing arm the source slots count the GAS even when the
   target read is at position zero. The read is outside the source cut. *)
Theorem continuing_create_cut_one_gas:
  c = mk_inst 0 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created"] /\
  g = mk_inst 1 GAS [] ["gas"] /\ read = mk_inst 2 MLOAD [Lit 64w] ["v"] /\
  ~s.vs_call_ctx.cc_static /\ s.vs_outcomes <> [] /\ s.vs_gas_readings = [reading] ==>
  ?after_create u.
    step_inst_base c s = OK after_create /\ step_inst_base g after_create = OK u /\
    ~window_dependent (set c.inst_outputs) (read_effects c.inst_opcode)
      (window_write_effects c.inst_opcode) read /\
    gas_cut 1 s s /\ ~gas_cut 1 s u /\
    1 <= LENGTH (FILTER (\i. i.inst_opcode = GAS) (TAKE 2 [c; g; read]))
Proof
  rpt strip_tac >>
  simp[mk_inst_def, step_inst_base_def, exec_create_def, eval_operands_def,
       eval_operand_def, exec_gas_def, gas_cut_def, update_var_def] >>
  simp[window_dependent_def, inst_uses_def, operand_vars_def, operand_var_def] >>
  simp[window_write_effects_def, read_effects_def, write_effects_def, empty_effects_def] >>
  simp[all_effects_def, IN_DISJOINT]
QED

(* The post-EXTCODECOPY setup on the source side uses only ASSIGN and ADD,
   and does not change the local's pointer. *)
Triviality c2_setup_trace_frame:
  !xs s t.
    EVERY (\i. MEM i.inst_opcode [ASSIGN; ADD] /\ ~MEM "18" i.inst_outputs) xs /\
    inv_ev_ftrace orc p d C xs s t ==>
    lookup_var "18" t = lookup_var "18" s /\
    t.vs_memory = s.vs_memory /\ t.vs_initial_fmp = s.vs_initial_fmp
Proof
  Induct >- simp[inv_ev_ftrace_def] >>
  rpt gen_tac >> simp[Once inv_ev_ftrace_def] >> strip_tac >>
  qpat_assum `!s t. _`
    (mp_tac o Q.SPECL [`u with vs_inst_idx := SUC s.vs_inst_idx`, `t`]) >>
  impl_tac >- fs[] >>
  strip_tac >>
  qpat_x_assum `ev_step _ _ _ _ _ h s = OK _` mp_tac >>
  simp[Once ev_step_def] >>
  simp[Once step_inst_base_def] >>
  simp[exec_pure2_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[update_var_def, lookup_var_def, FLOOKUP_UPDATE]
QED

(* A single normalized C2 observation. Source reach comes from its real
   prefix. The scheduling cut at EXTCODECOPY is the remaining input. *)
Theorem c2_observation_from_prefixes:
  c = mk_inst cid CREATE [Var "123"; Var "39"; Var "40"] ["41"] /\
  x = mk_inst xid ASSIGN [Var "18"] ["124"] /\
  read = mk_inst rid MLOAD [Var "124"] ["42"] /\
  bb.bb_instructions = pre ++ setup ++ c::x::read::post /\
  EVERY (\i. MEM i.inst_opcode [ASSIGN; ADD] /\ ~MEM "18" i.inst_outputs) setup /\
  source.vs_inst_idx = LENGTH pre /\ lookup_block source.vs_current_bb fn.fn_blocks = SOME bb /\
  ev_reachable orc initial C p d fn first source /\
  get_instruction bb source.vs_inst_idx = SOME first /\
  inv_ev_prefix orc p d C bb (LENGTH setup) source s /\
  inv_ev_ftrace orc p d C' (taken ++ [x]) target t /\
  (!u. inv_ev_ftrace orc p d C' taken target u ==>
     source.vs_memory = u.vs_memory /\ source.vs_initial_fmp = u.vs_initial_fmp /\
     lookup_var "18" source = SOME off /\ lookup_var "18" u = SOME off) /\
  EVERY wf_function C.ctx_functions /\ FINITE {e | orc e <> 0w} /\
  (!rs. o1_lowered_windows C (initial with vs_gas_readings := rs)) /\
  max_live_eom C = SOME eom /\
  (!s'. s'.vs_current_bb = s.vs_current_bb /\
    s'.vs_inst_idx = SUC (SUC s.vs_inst_idx) ==> ~mem_check_exempt fn read s') /\
  P t.vs_requests ==>
  lowered_mem_fact eom C' fn' read t
Proof
  strip_tac >>
  `inv_ev_ftrace orc p d C setup source s` by
    (irule (iffRL inv_ev_ftrace_slice) >>
     qexistsl [`pre`, `c::x::read::post`, `bb`] >> simp[]) >>
  drule_all_then strip_assume_tac c2_setup_trace_frame >>
  `s.vs_inst_idx = LENGTH (pre ++ setup) /\
    s.vs_current_bb = source.vs_current_bb` by
    metis_tac[inv_ev_ftrace_idx, inv_ev_ftrace_current_bb, LENGTH_APPEND] >>
  `get_instruction bb s.vs_inst_idx = SOME c /\
    get_instruction bb (SUC s.vs_inst_idx) = SOME x /\
    get_instruction bb (SUC (SUC s.vs_inst_idx)) = SOME read` by
    simp[get_instruction_def, EL_APPEND_EQN, APPEND_ASSOC, arithmeticTheory.ADD1] >>
  `MEM bb fn.fn_blocks /\ bb.bb_label = source.vs_current_bb` by
    metis_tac[lookup_block_def, venomExecPropsTheory.lookup_block_label, venomExecPropsTheory.FIND_MEM] >>
  `ev_reachable orc initial C p d fn c s` by metis_tac[inv_ev_prefix_reachable] >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ (_ ++ [x]) _ _`
    (strip_assume_tac o REWRITE_RULE [inv_ev_ftrace_append]) >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `inv_ev_ftrace _ _ _ _ [x] _ _` mp_tac >>
  simp[inv_ev_ftrace_def, ev_step_def, step_inst_base_def, exec_pure1_def,
       mk_inst_def, eval_operand_def] >>
  strip_tac >>
  mp_tac (Q.INST [`ctx` |-> `C`, `s` |-> `initial`] gas_oracle_to_list) >>
  simp[] >> strip_tac >>
  qpat_x_assum `!p d fn inst t. ev_reachable _ _ _ p d fn inst t ==> _`
    (drule_then strip_assume_tac) >>
  rename1 `raw_reachable (initial with vs_gas_readings := rs0) C fn c
    (s with vs_gas_readings := ws)` >>
  mp_tac (Q.INST [`s` |-> `s with vs_gas_readings := ws`,
    `initial` |-> `initial with vs_gas_readings := rs0`,
    `w` |-> `(update_var "124" off s) with
       <|vs_inst_idx := SUC (SUC s.vs_inst_idx); vs_gas_readings := ws|>`]
    c2_hoisted_index_lowered_mem_fact) >>
  gvs[mk_inst_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE]
QED

(* This is the successful-source arm of the coverage branch, after the
   source's slot count for the read has reached n. *)
Theorem continuing_create_cut_coverage:
  LENGTH Mcut = LENGTH Ecut /\ n <= LENGTH Mcut /\
  n <= LENGTH low /\ low <<= full /\ Ecut <<= full /\ sites = Ecut ++ later ==>
  TAKE n low <<= sites
Proof
  strip_tac >>
  `n <= LENGTH Ecut` by simp[] >>
  `TAKE n low = TAKE n Ecut` by
    (qsuff_tac `TAKE n low = TAKE n full /\ TAKE n Ecut = TAKE n full` >- simp[] >>
     qpat_x_assum `low <<= full` (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     qpat_x_assum `Ecut <<= full` (strip_assume_tac o REWRITE_RULE [rich_listTheory.IS_PREFIX_APPEND]) >>
     Q.UNDISCH_THEN `full = low ++ l` (fn th => mp_tac th) >>
     simp[rich_listTheory.TAKE_APPEND1] >> metis_tac[rich_listTheory.TAKE_APPEND1]) >>
  irule rich_listTheory.IS_PREFIX_TRANS >> qexists_tac `Ecut` >>
  conj_tac
  >- (simp[rich_listTheory.IS_PREFIX_APPEND] >> qexists_tac `later` >> simp[]) >>
  simp[rich_listTheory.IS_PREFIX_EQ_TAKE] >> qexists_tac `n` >> simp[]
QED
