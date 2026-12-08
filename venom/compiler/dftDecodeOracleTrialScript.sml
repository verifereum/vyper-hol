Theory dftDecodeOracleTrial
Ancestors
  decodeAbortDefs ptrDiscipline dftGasInvPairedHistory dftGasInvOracleFrame
  dftGasInvPrefixRun dftGasInvPrefixReach o1PassContract
  dftGasOracleDefs dftDefs contextCodegenRel venomExecSemantics venomInst
  venomState venomEffects venomExecProofs list rich_list finite_map words
Libs
  stepInstBaseLib

Definition trial_block_def:
  trial_block insts = <|bb_label := "entry"; bb_instructions := insts|>
End

Definition alloca_read_def:
  alloca_read = mk_inst 3 MLOAD [Var "a"] ["x"]
End

Definition alloca_window_def:
  alloca_window read =
    trial_block
      [mk_inst 0 ALLOCA [Lit 32w] ["q"];
       read;
       mk_inst 2 ADD [Var "q"; Lit 32w] ["a"];
       alloca_read;
       mk_inst 4 EQ [Var "x"; Var "x"] ["t"];
       mk_inst 5 AND [Var "t"; Var "g"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []]
End

Definition store_read_def:
  store_read = mk_inst 2 MLOAD [Lit 64w] ["x"]
End

Definition store_window_def:
  store_window read =
    trial_block
      [read;
       mk_inst 1 SSTORE [Lit 0w; Var "g"] [];
       store_read;
       mk_inst 3 SLOAD [Lit 0w] ["u"];
       mk_inst 4 LT [Var "x"; Var "x"] ["t"];
       mk_inst 5 AND [Var "t"; Var "u"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []]
End

Definition dead_gas_window_def:
  dead_gas_window =
    trial_block
      [mk_inst 0 GAS [] ["g"];
       mk_inst 1 MLOAD [Lit 64w] ["x"];
       mk_inst 2 ADD [Var "x"; Lit 1w] ["e1"];
       mk_inst 3 ADD [Var "g"; Lit 1w] ["e2"];
       mk_inst 4 LT [Var "x"; Var "x"] ["t"];
       mk_inst 5 ASSERT [Var "t"] [];
       mk_inst 6 STOP [] []]
End

Definition builtin_pre_def:
  builtin_pre = [
    mk_inst 0 CALLVALUE [] ["%7"];
    mk_inst 1 ISZERO [Var "%7"] ["%8"];
    mk_inst 2 ASSERT [Var "%8"] [];
    mk_inst 3 CALLDATASIZE [] ["%9"];
    mk_inst 4 ASSIGN [Lit 36w] ["%350"];
    mk_inst 5 LT [Var "%9"; Var "%350"] ["%10"];
    mk_inst 6 ISZERO [Var "%10"] ["%11"];
    mk_inst 7 ASSERT [Var "%11"] [];
    mk_inst 8 ASSIGN [Lit 0w] ["%351"];
    mk_inst 9 ASSIGN [Lit 4w] ["%352"];
    mk_inst 10 ADD [Var "%352"; Var "%351"] ["%12"];
    mk_inst 11 CALLDATALOAD [Var "%12"] ["%13"];
    mk_inst 12 ASSIGN [Lit 4w] ["%353"];
    mk_inst 13 ADD [Var "%353"; Var "%13"] ["%14"];
    mk_inst 14 ASSIGN [Lit 4w] ["%354"];
    mk_inst 15 ASSIGN [Var "%14"] ["%355"];
    mk_inst 16 LT [Var "%355"; Var "%354"] ["%15"];
    mk_inst 17 ISZERO [Var "%15"] ["%16"];
    mk_inst 18 ASSERT [Var "%16"] [];
    mk_inst 19 ASSIGN [Lit 224w] ["%17"];
    mk_inst 20 ASSIGN [Var "%14"] ["%356"];
    mk_inst 21 CALLDATALOAD [Var "%356"] ["%18"];
    mk_inst 22 ASSIGN [Lit 256w] ["%357"];
    mk_inst 23 GT [Var "%18"; Var "%357"] ["%19"];
    mk_inst 24 ISZERO [Var "%19"] ["%20"];
    mk_inst 25 ASSERT [Var "%20"] [];
    mk_inst 26 ASSIGN [Lit 288w] ["%358"];
    mk_inst 27 ASSIGN [Var "%14"] ["%359"];
    mk_inst 28 ASSIGN [Var "%17"] ["%360"];
    mk_inst 29 CALLDATACOPY [Var "%360"; Var "%359"; Var "%358"] [];
    mk_inst 30 ASSIGN [Var "%17"] ["%361"];
    mk_inst 31 MLOAD [Var "%361"] ["%21"];
    mk_inst 32 ASSIGN [Lit 32w] ["%362"];
    mk_inst 33 ASSIGN [Var "%17"] ["%363"];
    mk_inst 34 ADD [Var "%363"; Var "%362"] ["%22"];
    mk_inst 35 ASSIGN [Var "%21"] ["%364"];
    mk_inst 36 ASSIGN [Var "%22"] ["%365"];
    mk_inst 37 ADD [Var "%365"; Var "%364"] ["%23"];
    mk_inst 38 ASSIGN [Lit 32w] ["%366"];
    mk_inst 39 ASSIGN [Var "%21"] ["%367"];
    mk_inst 40 LT [Var "%367"; Var "%366"] ["%24"];
    mk_inst 41 ISZERO [Var "%24"] ["%25"];
    mk_inst 42 ASSIGN [Lit 192w] ["%368"];
    mk_inst 43 ASSIGN [Var "%21"] ["%369"];
    mk_inst 44 GT [Var "%369"; Var "%368"] ["%26"];
    mk_inst 45 ISZERO [Var "%26"] ["%27"];
    mk_inst 46 AND [Var "%25"; Var "%27"] ["%28"];
    mk_inst 47 ASSERT [Var "%28"] [];
    mk_inst 48 ASSIGN [Lit 64w] ["%29"];
    mk_inst 49 ASSIGN [Lit 32w] ["%370"];
    mk_inst 50 ASSIGN [Var "%22"] ["%371"];
    mk_inst 51 ADD [Var "%371"; Var "%370"] ["%30"];
    mk_inst 52 ASSIGN [Var "%23"] ["%372"];
    mk_inst 53 GT [Var "%30"; Var "%372"] ["%31"];
    mk_inst 54 ISZERO [Var "%31"] ["%32"];
    mk_inst 55 ASSERT [Var "%32"] [];
    mk_inst 56 ASSIGN [Lit 0w] ["%373"];
    mk_inst 57 ASSIGN [Var "%22"] ["%374"];
    mk_inst 58 ADD [Var "%374"; Var "%373"] ["%33"];
    mk_inst 59 MLOAD [Var "%33"] ["%34"];
    mk_inst 60 ASSIGN [Var "%22"] ["%375"];
    mk_inst 61 ADD [Var "%375"; Var "%34"] ["%35"];
    mk_inst 62 ASSIGN [Var "%22"] ["%376"];
    mk_inst 63 ASSIGN [Var "%35"] ["%377"];
    mk_inst 64 LT [Var "%377"; Var "%376"] ["%36"];
    mk_inst 65 ASSIGN [Var "%23"] ["%378"];
    mk_inst 66 ASSIGN [Var "%35"] ["%379"];
    mk_inst 67 GT [Var "%379"; Var "%378"] ["%37"];
    mk_inst 68 OR [Var "%36"; Var "%37"] ["%38"];
    mk_inst 69 ISZERO [Var "%38"] ["%39"];
    mk_inst 70 ASSERT [Var "%39"] [];
    mk_inst 71 ASSIGN [Lit 0w] ["%380"];
    mk_inst 72 ASSIGN [Var "%29"] ["%381"];
    mk_inst 73 ADD [Var "%381"; Var "%380"] ["%40"];
    mk_inst 74 ASSIGN [Var "%35"] ["%382"];
    mk_inst 75 MLOAD [Var "%382"] ["%41"];
    mk_inst 76 ASSIGN [Lit 4w] ["%383"];
    mk_inst 77 ASSIGN [Var "%41"] ["%384"];
    mk_inst 78 GT [Var "%384"; Var "%383"] ["%42"];
    mk_inst 79 ISZERO [Var "%42"] ["%43"];
    mk_inst 80 ASSERT [Var "%43"] [];
    mk_inst 81 ASSIGN [Lit 32w] ["%385"];
    mk_inst 82 ASSIGN [Var "%41"] ["%386"];
    mk_inst 83 MUL [Var "%386"; Var "%385"] ["%44"];
    mk_inst 84 ASSIGN [Lit 32w] ["%387"];
    mk_inst 85 ADD [Var "%44"; Var "%387"] ["%45"];
    mk_inst 86 ASSIGN [Var "%35"] ["%388"];
    mk_inst 87 ADD [Var "%388"; Var "%45"] ["%46"];
    mk_inst 88 ASSIGN [Var "%23"] ["%389"];
    mk_inst 89 GT [Var "%46"; Var "%389"] ["%47"];
    mk_inst 90 ISZERO [Var "%47"] ["%48"];
    mk_inst 91 ASSERT [Var "%48"] [];
    mk_inst 92 ASSIGN [Var "%35"] ["%390"];
    mk_inst 93 MLOAD [Var "%390"] ["%49"];
    mk_inst 94 ASSIGN [Var "%49"] ["%391"];
    mk_inst 95 ASSIGN [Var "%40"] ["%392"];
    mk_inst 96 MSTORE [Var "%392"; Var "%391"] [];
    mk_inst 97 ASSIGN [Lit 32w] ["%393"];
    mk_inst 98 ASSIGN [Var "%49"] ["%394"];
    mk_inst 99 MUL [Var "%394"; Var "%393"] ["%50"];
    mk_inst 100 ASSIGN [Lit 32w] ["%395"];
    mk_inst 101 ASSIGN [Var "%35"] ["%396"];
    mk_inst 102 ADD [Var "%396"; Var "%395"] ["%51"];
    mk_inst 103 ASSIGN [Lit 32w] ["%397"];
    mk_inst 104 ASSIGN [Var "%40"] ["%398"];
    mk_inst 105 ADD [Var "%398"; Var "%397"] ["%52"];
    mk_inst 106 MCOPY [Var "%52"; Var "%51"; Var "%50"] [];
    mk_inst 107 ASSIGN [Lit 224w] ["%53"];
    mk_inst 108 ASSIGN [Lit 0w] ["%54"];
    mk_inst 109 ASSIGN [Lit 32w] ["%399"];
    mk_inst 110 ASSIGN [Var "%54"] ["%400"];
    mk_inst 111 MSTORE [Var "%400"; Var "%399"] [];
    mk_inst 112 ASSIGN [Lit 0w] ["%401"];
    mk_inst 113 ASSIGN [Var "%29"] ["%402"];
    mk_inst 114 ADD [Var "%402"; Var "%401"] ["%55"];
    mk_inst 115 ASSIGN [Lit 0w] ["%403"];
    mk_inst 116 ASSIGN [Var "%53"] ["%404"];
    mk_inst 117 ADD [Var "%404"; Var "%403"] ["%56"];
    mk_inst 118 ASSIGN [Var "%54"] ["%405"];
    mk_inst 119 MLOAD [Var "%405"] ["%57"];
    mk_inst 120 ASSIGN [Var "%57"] ["%406"];
    mk_inst 121 ASSIGN [Var "%53"] ["%407"];
    mk_inst 122 ADD [Var "%407"; Var "%406"] ["%58"];
    mk_inst 123 ASSIGN [Lit 0w] ["%59"];
    mk_inst 124 ASSIGN [Lit 0w] ["%408"];
    mk_inst 125 ASSIGN [Var "%59"] ["%409"];
    mk_inst 126 MSTORE [Var "%409"; Var "%408"] [];
    mk_inst 127 ASSIGN [Var "%55"] ["%410"];
    mk_inst 128 MLOAD [Var "%410"] ["%60"];
    mk_inst 129 ASSIGN [Var "%60"] ["%411"];
    mk_inst 130 ASSIGN [Var "%58"] ["%412"];
    mk_inst 131 MSTORE [Var "%412"; Var "%411"] [];
    mk_inst 132 ASSIGN [Lit 32w] ["%61"];
    mk_inst 133 ASSIGN [Lit 0w] ["%413"];
    mk_inst 134 ASSIGN [Var "%61"] ["%414"];
    mk_inst 135 MSTORE [Var "%414"; Var "%413"] [];
    mk_inst 136 JMP [Label "5_dyn_encode_hdr"] []
  ]
End

Definition pointer_window_def:
  pointer_window inserted =
    trial_block (TAKE 64 builtin_pre ++ inserted ++ DROP 64 builtin_pre)
End

val pointer_order_eval = EVAL ``MAP (\xs. TAKE 18 (DROP 54 (MAP (\i. i.inst_id)
    (dft_block [] (pointer_window xs)).bb_instructions)))
   [[mk_inst 137 GAS [] ["g"]];
    [mk_inst 137 CALLER [] ["g"]];
    [mk_inst 137 GAS [] ["g"]; mk_inst 138 SSTORE [Lit 0w; Var "g"] []]]``;

Theorem pointer_window_orders:
  MAP (\xs. TAKE 18 (DROP 54 (MAP (\i. i.inst_id)
    (dft_block [] (pointer_window xs)).bb_instructions)))
   [[mk_inst 137 GAS [] ["g"]];
    [mk_inst 137 CALLER [] ["g"]];
    [mk_inst 137 GAS [] ["g"]; mk_inst 138 SSTORE [Lit 0w; Var "g"] []]] =
  [[55; 137; 65; 57; 56; 58; 59; 60; 61; 66; 67; 62; 63; 64; 68; 69; 70; 74];
   [55; 137; 65; 57; 56; 58; 59; 60; 61; 66; 67; 62; 63; 64; 68; 69; 70; 74];
   [55; 137; 138; 65; 57; 56; 58; 59; 60; 61; 66; 67; 62; 63; 64; 68; 69; 70]]
Proof
  simp[pointer_order_eval]
QED

Theorem scheduled_gas_in_windows:
  MAP (\(start,n,bb). MAP (\i. i.inst_opcode)
      (TAKE n (DROP start (dft_block [] bb).bb_instructions)))
    [(2,4,alloca_window (mk_inst 1 GAS [] ["g"]));
     (0,6,store_window (mk_inst 0 GAS [] ["g"]));
     (0,5,dead_gas_window)] =
  [[MLOAD; EQ; GAS; AND];
   [MLOAD; LT; GAS; SSTORE; SLOAD; AND];
   [MLOAD; ADD; GAS; ADD; LT]] /\
  ~decode_prefix_opcode GAS
Proof
  EVAL_TAC
QED

Definition context_read_def:
  (context_read NONE = mk_inst 1 CALLER [] ["g"]) /\
  (context_read (SOME k) = mk_inst 1 SLOAD [Lit k] ["g"])
End

Definition context_word_def:
  (context_word NONE st = w2w st.vs_call_ctx.cc_caller) /\
  (context_word (SOME k) st = sload k st)
End

Definition alloca_scheduled_def:
  alloca_scheduled read =
    trial_block
      [mk_inst 0 ALLOCA [Lit 32w] ["q"];
       mk_inst 2 ADD [Var "q"; Lit 32w] ["a"];
       alloca_read;
       mk_inst 4 EQ [Var "x"; Var "x"] ["t"];
       read;
       mk_inst 5 AND [Var "g"; Var "t"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []]
End

Triviality alloca_schedule:
  dft_block [] (alloca_window (context_read key)) =
    alloca_scheduled (context_read key)
Proof
  Cases_on `key` >> EVAL_TAC >> simp[]
QED

Definition store_scheduled_def:
  store_scheduled read =
    trial_block
      [store_read;
       mk_inst 4 LT [Var "x"; Var "x"] ["t"];
       read;
       mk_inst 1 SSTORE [Lit 0w; Var "g"] [];
       mk_inst 3 SLOAD [Lit 0w] ["u"];
       mk_inst 5 AND [Var "u"; Var "t"] ["ok"];
       mk_inst 6 ASSERT [Var "ok"] [];
       mk_inst 7 STOP [] []]
End

Definition written_word_def:
  written_word w bb =
    bb with bb_instructions :=
      mk_inst 8 MSTORE [Lit 0w; Lit w] [] :: bb.bb_instructions
End

Triviality store_schedule:
  dft_block [] (store_window (mk_inst 0 CALLER [] ["g"])) =
    store_scheduled (mk_inst 0 CALLER [] ["g"]) /\
  dft_block [] (store_window (mk_inst 0 MLOAD [Lit 0w] ["g"])) =
    store_scheduled (mk_inst 0 MLOAD [Lit 0w] ["g"]) /\
  dft_block [] (written_word w (store_window (mk_inst 0 MLOAD [Lit 0w] ["g"]))) =
    written_word w (store_scheduled (mk_inst 0 MLOAD [Lit 0w] ["g"]))
Proof
  EVAL_TAC
QED

Triviality prefix_opcodes:
  decode_prefix_opcode MLOAD /\ decode_prefix_opcode LT /\
  decode_prefix_opcode EQ /\ decode_prefix_opcode CALLER /\
  decode_prefix_opcode SLOAD /\ decode_prefix_opcode SSTORE /\
  decode_prefix_opcode AND /\ decode_prefix_opcode ASSERT /\
  decode_prefix_opcode ADD /\ ~decode_prefix_opcode STOP
Proof
  EVAL_TAC
QED

val base_steps =
  map stepInstBaseLib.simp_opcode_clause
    [``MLOAD``, ``SLOAD``, ``SSTORE``, ``CALLER``, ``ALLOCA``, ``ADD``,
     ``EQ``, ``LT``, ``AND``, ``ASSERT``];
val replay_simps = base_steps @
  [prefix_opcodes, mk_inst_def, exec_read1_def, exec_read0_def, exec_write2_def,
   exec_pure1_def, exec_pure2_def, bool_to_word_def,
   eval_operand_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE,
   decode_fault_at_def, wordsTheory.WORD_AND_CLAUSES];

Triviality alloca_source_suffix:
  decode_abort_run
    (DROP 3 (alloca_window read).bb_instructions) st <=>
  IS_SOME (lookup_var "a" st) /\
  (?g. lookup_var "g" st = SOME g /\ 1w && g = 0w)
Proof
  Cases_on `lookup_var "a" st` >> Cases_on `lookup_var "g" st` >>
  fs (alloca_window_def :: alloca_read_def :: trial_block_def ::
      DROP_compute :: decode_abort_run_def :: replay_simps) >>
  gvs replay_simps
QED

Triviality alloca_target_suffix:
  IS_SOME (lookup_var "a" st) /\ 1w && context_word key st = 0w ==>
  decode_abort_run
    (DROP 2 (alloca_scheduled (context_read key)).bb_instructions) st
Proof
  Cases_on `key` >> Cases_on `lookup_var "a" st` >>
  gvs (alloca_scheduled_def :: context_read_def :: context_word_def ::
       alloca_read_def :: trial_block_def :: DROP_compute :: decode_abort_run_def ::
       sload_def :: contract_storage_def :: wordsTheory.WORD_AND_COMM :: replay_simps)
QED

Triviality store_target_suffix:
  ~st.vs_call_ctx.cc_static ==>
  decode_abort_run
    (store_scheduled (mk_inst 0 CALLER [] ["g"])).bb_instructions st /\
  decode_abort_run
    (store_scheduled (mk_inst 0 MLOAD [Lit 0w] ["g"])).bb_instructions st
Proof
  simp (store_scheduled_def :: store_read_def :: trial_block_def ::
        decode_abort_run_def :: sstore_def :: eval_operands_def ::
        replay_simps)
QED

val prefix_steps =
  map (fn n => CONV_RULE (LAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV numLib.REDUCE_CONV))))
    (Q.INST [`n` |-> n] inv_ev_prefix_suc))
    [`0`, `1`, `2`];
val reach_simps = prefix_steps @ replay_simps @
  [get_instruction_def, is_terminator_def, ev_step_def,
   exec_alloca_def, sload_def, contract_storage_def];

Triviality alloca_pair_history:
  entry.vs_inst_idx = 0 /\
  inv_ev_prefix orc p d C' (alloca_scheduled (context_read key)) 2 entry t ==>
  ?ss. inv_ev_prefix orc p d C (alloca_window (context_read key)) 3 entry ss /\
       ss.vs_inst_idx = 3 /\
       ss.vs_current_bb = entry.vs_current_bb /\
       lookup_var "a" ss = lookup_var "a" t /\
       lookup_var "g" ss = SOME (context_word key t)
Proof
  strip_tac >> Cases_on `FLOOKUP entry.vs_allocas 0`
  >- (Cases_on `key` >>
      gvs (alloca_scheduled_def :: alloca_window_def :: context_read_def ::
           context_word_def :: alloca_read_def :: trial_block_def :: reach_simps)) >>
  rename1 `FLOOKUP entry.vs_allocas 0 = SOME region` >>
  PairCases_on `region` >> Cases_on `key` >>
  gvs (alloca_scheduled_def :: alloca_window_def :: context_read_def ::
       context_word_def :: alloca_read_def :: trial_block_def :: reach_simps)
QED

Triviality alloca_window_layout:
  (alloca_window read).bb_label = "entry" /\
  (alloca_scheduled read).bb_label = "entry" /\
  phi_prefix_length (alloca_window read).bb_instructions = 0 /\
  get_instruction (alloca_window read) 3 = SOME alloca_read
Proof
  simp[alloca_window_def, alloca_scheduled_def, trial_block_def,
       phi_prefix_length_def, get_instruction_def, mk_inst_def]
QED

Triviality alloca_scheduled_at_read:
  get_instruction (alloca_scheduled (context_read key)) i = SOME alloca_read <=>
  i = 2
Proof
  Cases_on `i < 8` >-
    (`i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7`
      by decide_tac >>
     Cases_on `key` >>
     gvs[alloca_scheduled_def, trial_block_def, alloca_read_def, context_read_def,
         mk_inst_def, get_instruction_def]) >>
  simp[alloca_scheduled_def, trial_block_def, get_instruction_def] >> decide_tac
QED

(* The paired history behind the memory-range observation gives both
   schedules the same event frame and block entry. *)
Theorem dft_alloca_read_prefix_oracle:
  LIST_REL (\func func'. func' = dft_fn func) C.ctx_functions C'.ctx_functions /\
  LIST_REL dftRunRel$dft_fn_rel C.ctx_functions C'.ctx_functions /\
  C'.ctx_entry = C.ctx_entry /\ o1_ctx_shape C /\
  dftRunRel$ctx_labels_bound C initial.vs_labels /\ o1_run_state_ok initial /\
  C.ctx_functions = [func] /\
  func.fn_blocks = [alloca_window (context_read key)] /\
  func'.fn_blocks = [dft_block [] (alloca_window (context_read key))] /\
  ev_reachable orc initial C' p d func' alloca_read t ==>
  ?ss. ev_reachable orc initial C p d func alloca_read ss /\
       ss.vs_current_bb = t.vs_current_bb /\
       lookup_var "a" ss = lookup_var "a" t /\
       lookup_var "g" ss = SOME (context_word key t) /\
       (in_decode_abort_prefix func ss ==> in_decode_abort_prefix func' t)
Proof
  strip_tac >>
  `?entry first n.
      ev_reachable orc initial C p d func first entry /\
      active_inst func first entry /\
      entry.vs_current_bb = "entry" /\ entry.vs_inst_idx = 0 /\
      inv_ev_prefix orc p d C' (alloca_scheduled (context_read key)) n entry t /\
      get_instruction (alloca_scheduled (context_read key)) t.vs_inst_idx =
        SOME alloca_read /\
      t.vs_current_bb = entry.vs_current_bb /\ t.vs_inst_idx = n` by
    (drule inv_paired_history >> disch_then (qspec_then `C` mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> strip_tac >>
     gvs[alloca_schedule, lookup_block_def, FIND_thm, alloca_window_layout,
         AllCaseEqs()] >> metis_tac[]) >>
  `t.vs_inst_idx = 2 /\ n = 2` by fs[alloca_scheduled_at_read] >>
  gvs[] >>
  drule_all_then (qspec_then `C` strip_assume_tac) alloca_pair_history >>
  `ev_reachable orc initial C p d func alloca_read ss` by
    (irule inv_ev_prefix_reachable >>
     qexistsl_tac [`alloca_window (context_read key)`, `first`, `3`, `entry`] >>
     gvs[alloca_window_layout, active_inst_def, get_instruction_def] >>
     simp[alloca_window_def, trial_block_def]) >>
  qexists_tac `ss` >> simp[] >> strip_tac >>
  irule (iffRL in_decode_abort_prefix_def) >>
  qexists_tac `alloca_scheduled (context_read key)` >>
  simp[alloca_schedule, lookup_block_def, FIND_thm, alloca_window_layout] >>
  irule alloca_target_suffix >>
  gvs[in_decode_abort_prefix_def, lookup_block_def, FIND_thm,
      alloca_window_layout, alloca_source_suffix]
QED

Theorem dft_store_read_prefix_oracle:
  ev_reachable orc initial C' p d func' store_read t /\
  ~initial.vs_call_ctx.cc_static /\
  lookup_block t.vs_current_bb func'.fn_blocks = SOME (dft_block [] bb) /\
  ((t.vs_inst_idx = 0 /\
    (bb = store_window (mk_inst 0 CALLER [] ["g"]) \/
     bb = store_window (mk_inst 0 MLOAD [Lit 0w] ["g"]))) \/
   (?w. t.vs_inst_idx = 1 /\
        bb = written_word w (store_window (mk_inst 0 MLOAD [Lit 0w] ["g"])))) ==>
  in_decode_abort_prefix func' t
Proof
  strip_tac >>
  drule_all inv_ev_reachable_nonstatic >> strip_tac >>
  fs[in_decode_abort_prefix_def, store_schedule, DROP_compute, store_target_suffix] >>
  simp[written_word_def, DROP_compute, store_target_suffix]
QED
