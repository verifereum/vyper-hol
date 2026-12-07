Theory decodeWindowTrial
Ancestors
  decodeAbortDefs dftDefs venomInst venomState venomExecSemantics
  list rich_list relation finite_map words arithmetic

Definition trial_inst_feeds_def:
  trial_inst_feeds (insts : instruction list) j k <=>
    j < k /\ k < LENGTH insts /\
    ?v. MEM v (EL j insts).inst_outputs /\
        MEM (Var v) (EL k insts).inst_operands
End

Definition trial_window_anchored_def:
  trial_window_anchored insts i <=>
    !j k. j < i /\ i <= k /\ ~operand_only_opcode (EL j insts).inst_opcode /\
          TC (trial_inst_feeds insts) j k ==>
          ?a. j < a /\ a < i /\ (EL a insts).inst_opcode = ASSERT /\
              TC (trial_inst_feeds insts) j a
End

Definition trial_direct_feed_def:
  trial_direct_feed (insts : instruction list) j k <=>
    EXISTS (\v. MEM (Var v) (EL k insts).inst_operands)
      (EL j insts).inst_outputs
End

Definition trial_paths_def:
  (trial_paths insts j 0 = []) /\
  (trial_paths insts j (SUC k) =
    let paths = trial_paths insts j k in
    if k < LENGTH insts /\
       ((j < k /\ trial_direct_feed insts j k) \/
        EXISTS (\a. a < k /\ trial_direct_feed insts a k) paths)
    then k::paths else paths)
End

Theorem trial_paths_correct[local]:
  !n j k. MEM k (trial_paths insts j n) <=>
    k < n /\ TC (trial_inst_feeds insts) j k
Proof
  Induct >- simp[trial_paths_def] >>
  rpt gen_tac >>
  simp[trial_paths_def, LET_THM, COND_RAND, COND_RATOR,
       EXISTS_MEM, trial_direct_feed_def] >>
  `TC (trial_inst_feeds insts) j n <=>
       trial_inst_feeds insts j n \/
       ?a. TC (trial_inst_feeds insts) j a /\ trial_inst_feeds insts a n`
    by simp[Once TC_CASES2] >>
  `(k < SUC n) <=> k = n \/ k < n` by DECIDE_TAC >>
  pop_assum (fn th => PURE_REWRITE_TAC [th]) >>
  Cases_on `k = n` >> fs[trial_inst_feeds_def] >> metis_tac[]
QED

Definition trial_anchoring_check_def:
  trial_anchoring_check insts i <=>
    EVERY (\j.
      operand_only_opcode (EL j insts).inst_opcode \/
      let targets = trial_paths insts j (LENGTH insts) in
      EXISTS (\a. a < i /\ (EL a insts).inst_opcode = ASSERT) targets \/
      EVERY (\k. k < i) targets)
    (COUNT_LIST i)
End

Theorem trial_feed_bounds[local]:
  !j k. TC (trial_inst_feeds insts) j k ==> j < k /\ k < LENGTH insts
Proof
  ho_match_mp_tac TC_INDUCT >> simp[trial_inst_feeds_def] >> metis_tac[LESS_TRANS]
QED

Theorem trial_anchoring_check_correct[local]:
  trial_anchoring_check insts i <=> trial_window_anchored insts i
Proof
  simp[trial_anchoring_check_def, trial_window_anchored_def, LET_THM,
       EVERY_MEM, EXISTS_MEM, MEM_COUNT_LIST, trial_paths_correct] >>
  metis_tac[trial_feed_bounds, arithmeticTheory.NOT_LESS, LESS_TRANS]
QED

Definition split_decode_body_def:
  split_decode_body =
    [mk_inst 1 MLOAD [Var "over"] ["x"];
     mk_inst 2 EQ [Var "x"; Var "x"] ["t"];
     mk_inst 3 AND [Var "t"; Var "c"] ["ok"];
     mk_inst 4 ASSERT [Var "ok"] [];
     mk_inst 5 STOP [] []]
End

Definition split_decode_entry_def:
  split_decode_entry =
    [mk_inst 0 CALLER [] ["c"]; mk_inst 6 JMP [Label "B"] []]
End

Definition merged_decode_body_def:
  merged_decode_body = FRONT split_decode_entry ++ split_decode_body
End

Theorem split_merge_anchoring:
  trial_window_anchored split_decode_body 0 /\
  ~trial_window_anchored merged_decode_body 1
Proof
  REWRITE_TAC [GSYM trial_anchoring_check_correct] >>
  EVAL_TAC
QED

(* The two decoder blocks before and after O1 DFT in Vyper v0.5.0b3.
   IDs are the zero-based positions in the input block. *)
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

Definition builtin_post_def:
  builtin_post = [
    mk_inst 0 CALLVALUE [] ["%7"];
    mk_inst 1 ISZERO [Var "%7"] ["%8"];
    mk_inst 2 ASSERT [Var "%8"] [];
    mk_inst 4 ASSIGN [Lit 36w] ["%350"];
    mk_inst 3 CALLDATASIZE [] ["%9"];
    mk_inst 5 LT [Var "%9"; Var "%350"] ["%10"];
    mk_inst 6 ISZERO [Var "%10"] ["%11"];
    mk_inst 7 ASSERT [Var "%11"] [];
    mk_inst 8 ASSIGN [Lit 0w] ["%351"];
    mk_inst 9 ASSIGN [Lit 4w] ["%352"];
    mk_inst 10 ADD [Var "%352"; Var "%351"] ["%12"];
    mk_inst 11 CALLDATALOAD [Var "%12"] ["%13"];
    mk_inst 12 ASSIGN [Lit 4w] ["%353"];
    mk_inst 13 ADD [Var "%353"; Var "%13"] ["%14"];
    mk_inst 15 ASSIGN [Var "%14"] ["%355"];
    mk_inst 14 ASSIGN [Lit 4w] ["%354"];
    mk_inst 16 GT [Var "%354"; Var "%355"] ["%15"];
    mk_inst 17 ISZERO [Var "%15"] ["%16"];
    mk_inst 18 ASSERT [Var "%16"] [];
    mk_inst 20 ASSIGN [Var "%14"] ["%356"];
    mk_inst 21 CALLDATALOAD [Var "%356"] ["%18"];
    mk_inst 22 ASSIGN [Lit 256w] ["%357"];
    mk_inst 23 LT [Var "%357"; Var "%18"] ["%19"];
    mk_inst 24 ISZERO [Var "%19"] ["%20"];
    mk_inst 25 ASSERT [Var "%20"] [];
    mk_inst 26 ASSIGN [Lit 288w] ["%358"];
    mk_inst 27 ASSIGN [Var "%14"] ["%359"];
    mk_inst 19 ASSIGN [Lit 224w] ["%17"];
    mk_inst 28 ASSIGN [Var "%17"] ["%360"];
    mk_inst 29 CALLDATACOPY [Var "%360"; Var "%359"; Var "%358"] [];
    mk_inst 30 ASSIGN [Var "%17"] ["%361"];
    mk_inst 31 MLOAD [Var "%361"] ["%21"];
    mk_inst 43 ASSIGN [Var "%21"] ["%369"];
    mk_inst 42 ASSIGN [Lit 192w] ["%368"];
    mk_inst 44 LT [Var "%368"; Var "%369"] ["%26"];
    mk_inst 45 ISZERO [Var "%26"] ["%27"];
    mk_inst 39 ASSIGN [Var "%21"] ["%367"];
    mk_inst 38 ASSIGN [Lit 32w] ["%366"];
    mk_inst 40 GT [Var "%366"; Var "%367"] ["%24"];
    mk_inst 41 ISZERO [Var "%24"] ["%25"];
    mk_inst 46 AND [Var "%25"; Var "%27"] ["%28"];
    mk_inst 47 ASSERT [Var "%28"] [];
    mk_inst 35 ASSIGN [Var "%21"] ["%364"];
    mk_inst 33 ASSIGN [Var "%17"] ["%363"];
    mk_inst 32 ASSIGN [Lit 32w] ["%362"];
    mk_inst 34 ADD [Var "%362"; Var "%363"] ["%22"];
    mk_inst 36 ASSIGN [Var "%22"] ["%365"];
    mk_inst 37 ADD [Var "%365"; Var "%364"] ["%23"];
    mk_inst 52 ASSIGN [Var "%23"] ["%372"];
    mk_inst 50 ASSIGN [Var "%22"] ["%371"];
    mk_inst 49 ASSIGN [Lit 32w] ["%370"];
    mk_inst 51 ADD [Var "%370"; Var "%371"] ["%30"];
    mk_inst 53 GT [Var "%30"; Var "%372"] ["%31"];
    mk_inst 54 ISZERO [Var "%31"] ["%32"];
    mk_inst 55 ASSERT [Var "%32"] [];
    mk_inst 65 ASSIGN [Var "%23"] ["%378"];
    mk_inst 57 ASSIGN [Var "%22"] ["%374"];
    mk_inst 56 ASSIGN [Lit 0w] ["%373"];
    mk_inst 58 ADD [Var "%373"; Var "%374"] ["%33"];
    mk_inst 59 MLOAD [Var "%33"] ["%34"];
    mk_inst 60 ASSIGN [Var "%22"] ["%375"];
    mk_inst 61 ADD [Var "%375"; Var "%34"] ["%35"];
    mk_inst 66 ASSIGN [Var "%35"] ["%379"];
    mk_inst 67 GT [Var "%379"; Var "%378"] ["%37"];
    mk_inst 62 ASSIGN [Var "%22"] ["%376"];
    mk_inst 63 ASSIGN [Var "%35"] ["%377"];
    mk_inst 64 LT [Var "%377"; Var "%376"] ["%36"];
    mk_inst 68 OR [Var "%36"; Var "%37"] ["%38"];
    mk_inst 69 ISZERO [Var "%38"] ["%39"];
    mk_inst 70 ASSERT [Var "%39"] [];
    mk_inst 74 ASSIGN [Var "%35"] ["%382"];
    mk_inst 75 MLOAD [Var "%382"] ["%41"];
    mk_inst 77 ASSIGN [Var "%41"] ["%384"];
    mk_inst 76 ASSIGN [Lit 4w] ["%383"];
    mk_inst 78 LT [Var "%383"; Var "%384"] ["%42"];
    mk_inst 79 ISZERO [Var "%42"] ["%43"];
    mk_inst 80 ASSERT [Var "%43"] [];
    mk_inst 88 ASSIGN [Var "%23"] ["%389"];
    mk_inst 82 ASSIGN [Var "%41"] ["%386"];
    mk_inst 81 ASSIGN [Lit 32w] ["%385"];
    mk_inst 83 MUL [Var "%385"; Var "%386"] ["%44"];
    mk_inst 84 ASSIGN [Lit 32w] ["%387"];
    mk_inst 85 ADD [Var "%387"; Var "%44"] ["%45"];
    mk_inst 86 ASSIGN [Var "%35"] ["%388"];
    mk_inst 87 ADD [Var "%388"; Var "%45"] ["%46"];
    mk_inst 89 GT [Var "%46"; Var "%389"] ["%47"];
    mk_inst 90 ISZERO [Var "%47"] ["%48"];
    mk_inst 91 ASSERT [Var "%48"] [];
    mk_inst 107 ASSIGN [Lit 224w] ["%53"];
    mk_inst 116 ASSIGN [Var "%53"] ["%404"];
    mk_inst 115 ASSIGN [Lit 0w] ["%403"];
    mk_inst 117 ADD [Var "%403"; Var "%404"] ["%56"];
    mk_inst 92 ASSIGN [Var "%35"] ["%390"];
    mk_inst 93 MLOAD [Var "%390"] ["%49"];
    mk_inst 94 ASSIGN [Var "%49"] ["%391"];
    mk_inst 48 ASSIGN [Lit 64w] ["%29"];
    mk_inst 72 ASSIGN [Var "%29"] ["%381"];
    mk_inst 71 ASSIGN [Lit 0w] ["%380"];
    mk_inst 73 ADD [Var "%380"; Var "%381"] ["%40"];
    mk_inst 95 ASSIGN [Var "%40"] ["%392"];
    mk_inst 96 MSTORE [Var "%392"; Var "%391"] [];
    mk_inst 98 ASSIGN [Var "%49"] ["%394"];
    mk_inst 97 ASSIGN [Lit 32w] ["%393"];
    mk_inst 99 MUL [Var "%393"; Var "%394"] ["%50"];
    mk_inst 101 ASSIGN [Var "%35"] ["%396"];
    mk_inst 100 ASSIGN [Lit 32w] ["%395"];
    mk_inst 102 ADD [Var "%395"; Var "%396"] ["%51"];
    mk_inst 104 ASSIGN [Var "%40"] ["%398"];
    mk_inst 103 ASSIGN [Lit 32w] ["%397"];
    mk_inst 105 ADD [Var "%397"; Var "%398"] ["%52"];
    mk_inst 106 MCOPY [Var "%52"; Var "%51"; Var "%50"] [];
    mk_inst 109 ASSIGN [Lit 32w] ["%399"];
    mk_inst 108 ASSIGN [Lit 0w] ["%54"];
    mk_inst 110 ASSIGN [Var "%54"] ["%400"];
    mk_inst 111 MSTORE [Var "%400"; Var "%399"] [];
    mk_inst 118 ASSIGN [Var "%54"] ["%405"];
    mk_inst 119 MLOAD [Var "%405"] ["%57"];
    mk_inst 124 ASSIGN [Lit 0w] ["%408"];
    mk_inst 123 ASSIGN [Lit 0w] ["%59"];
    mk_inst 125 ASSIGN [Var "%59"] ["%409"];
    mk_inst 126 MSTORE [Var "%409"; Var "%408"] [];
    mk_inst 113 ASSIGN [Var "%29"] ["%402"];
    mk_inst 112 ASSIGN [Lit 0w] ["%401"];
    mk_inst 114 ADD [Var "%401"; Var "%402"] ["%55"];
    mk_inst 127 ASSIGN [Var "%55"] ["%410"];
    mk_inst 128 MLOAD [Var "%410"] ["%60"];
    mk_inst 129 ASSIGN [Var "%60"] ["%411"];
    mk_inst 120 ASSIGN [Var "%57"] ["%406"];
    mk_inst 121 ASSIGN [Var "%53"] ["%407"];
    mk_inst 122 ADD [Var "%407"; Var "%406"] ["%58"];
    mk_inst 130 ASSIGN [Var "%58"] ["%412"];
    mk_inst 131 MSTORE [Var "%412"; Var "%411"] [];
    mk_inst 133 ASSIGN [Lit 0w] ["%413"];
    mk_inst 132 ASSIGN [Lit 32w] ["%61"];
    mk_inst 134 ASSIGN [Var "%61"] ["%414"];
    mk_inst 135 MSTORE [Var "%414"; Var "%413"] [];
    mk_inst 136 JMP [Label "5_dyn_encode_hdr"] []
  ]
End

Definition extcall_pre_def:
  extcall_pre = [
    mk_inst 0 ASSIGN [Lit 64w] ["%24"];
    mk_inst 1 RETURNDATASIZE [] ["%25"];
    mk_inst 2 ASSIGN [Lit 32w] ["%377"];
    mk_inst 3 ASSIGN [Var "%25"] ["%378"];
    mk_inst 4 LT [Var "%378"; Var "%377"] ["%26"];
    mk_inst 5 ISZERO [Var "%26"] ["%27"];
    mk_inst 6 ASSERT [Var "%27"] [];
    mk_inst 7 ASSIGN [Lit 192w] ["%379"];
    mk_inst 8 ASSIGN [Var "%25"] ["%380"];
    mk_inst 9 LT [Var "%380"; Var "%379"] ["%28"];
    mk_inst 10 ASSIGN [Lit 192w] ["%381"];
    mk_inst 11 ASSIGN [Var "%25"] ["%382"];
    mk_inst 12 XOR [Var "%382"; Var "%381"] ["%29"];
    mk_inst 13 MUL [Var "%28"; Var "%29"] ["%30"];
    mk_inst 14 ASSIGN [Lit 192w] ["%383"];
    mk_inst 15 XOR [Var "%383"; Var "%30"] ["%31"];
    mk_inst 16 ASSIGN [Var "%19"] ["%384"];
    mk_inst 17 ADD [Var "%384"; Var "%31"] ["%32"];
    mk_inst 18 ASSIGN [Lit 32w] ["%385"];
    mk_inst 19 ASSIGN [Var "%19"] ["%386"];
    mk_inst 20 ADD [Var "%386"; Var "%385"] ["%33"];
    mk_inst 21 ASSIGN [Var "%32"] ["%387"];
    mk_inst 22 GT [Var "%33"; Var "%387"] ["%34"];
    mk_inst 23 ISZERO [Var "%34"] ["%35"];
    mk_inst 24 ASSERT [Var "%35"] [];
    mk_inst 25 ASSIGN [Lit 0w] ["%388"];
    mk_inst 26 ASSIGN [Var "%19"] ["%389"];
    mk_inst 27 ADD [Var "%389"; Var "%388"] ["%36"];
    mk_inst 28 MLOAD [Var "%36"] ["%37"];
    mk_inst 29 ASSIGN [Var "%19"] ["%390"];
    mk_inst 30 ADD [Var "%390"; Var "%37"] ["%38"];
    mk_inst 31 ASSIGN [Var "%19"] ["%391"];
    mk_inst 32 ASSIGN [Var "%38"] ["%392"];
    mk_inst 33 LT [Var "%392"; Var "%391"] ["%39"];
    mk_inst 34 ASSIGN [Var "%32"] ["%393"];
    mk_inst 35 ASSIGN [Var "%38"] ["%394"];
    mk_inst 36 GT [Var "%394"; Var "%393"] ["%40"];
    mk_inst 37 OR [Var "%39"; Var "%40"] ["%41"];
    mk_inst 38 ISZERO [Var "%41"] ["%42"];
    mk_inst 39 ASSERT [Var "%42"] [];
    mk_inst 40 ASSIGN [Lit 0w] ["%395"];
    mk_inst 41 ASSIGN [Var "%24"] ["%396"];
    mk_inst 42 ADD [Var "%396"; Var "%395"] ["%43"];
    mk_inst 43 ASSIGN [Var "%38"] ["%397"];
    mk_inst 44 MLOAD [Var "%397"] ["%44"];
    mk_inst 45 ASSIGN [Lit 4w] ["%398"];
    mk_inst 46 ASSIGN [Var "%44"] ["%399"];
    mk_inst 47 GT [Var "%399"; Var "%398"] ["%45"];
    mk_inst 48 ISZERO [Var "%45"] ["%46"];
    mk_inst 49 ASSERT [Var "%46"] [];
    mk_inst 50 ASSIGN [Lit 32w] ["%400"];
    mk_inst 51 ASSIGN [Var "%44"] ["%401"];
    mk_inst 52 MUL [Var "%401"; Var "%400"] ["%47"];
    mk_inst 53 ASSIGN [Lit 32w] ["%402"];
    mk_inst 54 ADD [Var "%47"; Var "%402"] ["%48"];
    mk_inst 55 ASSIGN [Var "%38"] ["%403"];
    mk_inst 56 ADD [Var "%403"; Var "%48"] ["%49"];
    mk_inst 57 ASSIGN [Var "%32"] ["%404"];
    mk_inst 58 GT [Var "%49"; Var "%404"] ["%50"];
    mk_inst 59 ISZERO [Var "%50"] ["%51"];
    mk_inst 60 ASSERT [Var "%51"] [];
    mk_inst 61 ASSIGN [Var "%38"] ["%405"];
    mk_inst 62 MLOAD [Var "%405"] ["%52"];
    mk_inst 63 ASSIGN [Var "%52"] ["%406"];
    mk_inst 64 ASSIGN [Var "%43"] ["%407"];
    mk_inst 65 MSTORE [Var "%407"; Var "%406"] [];
    mk_inst 66 ASSIGN [Lit 32w] ["%408"];
    mk_inst 67 ASSIGN [Var "%52"] ["%409"];
    mk_inst 68 MUL [Var "%409"; Var "%408"] ["%53"];
    mk_inst 69 ASSIGN [Lit 32w] ["%410"];
    mk_inst 70 ASSIGN [Var "%38"] ["%411"];
    mk_inst 71 ADD [Var "%411"; Var "%410"] ["%54"];
    mk_inst 72 ASSIGN [Lit 32w] ["%412"];
    mk_inst 73 ASSIGN [Var "%43"] ["%413"];
    mk_inst 74 ADD [Var "%413"; Var "%412"] ["%55"];
    mk_inst 75 MCOPY [Var "%55"; Var "%54"; Var "%53"] [];
    mk_inst 76 ASSIGN [Lit 224w] ["%56"];
    mk_inst 77 ASSIGN [Lit 0w] ["%57"];
    mk_inst 78 ASSIGN [Lit 32w] ["%414"];
    mk_inst 79 ASSIGN [Var "%57"] ["%415"];
    mk_inst 80 MSTORE [Var "%415"; Var "%414"] [];
    mk_inst 81 ASSIGN [Lit 0w] ["%416"];
    mk_inst 82 ASSIGN [Var "%24"] ["%417"];
    mk_inst 83 ADD [Var "%417"; Var "%416"] ["%58"];
    mk_inst 84 ASSIGN [Lit 0w] ["%418"];
    mk_inst 85 ASSIGN [Var "%56"] ["%419"];
    mk_inst 86 ADD [Var "%419"; Var "%418"] ["%59"];
    mk_inst 87 ASSIGN [Var "%57"] ["%420"];
    mk_inst 88 MLOAD [Var "%420"] ["%60"];
    mk_inst 89 ASSIGN [Var "%60"] ["%421"];
    mk_inst 90 ASSIGN [Var "%56"] ["%422"];
    mk_inst 91 ADD [Var "%422"; Var "%421"] ["%61"];
    mk_inst 92 ASSIGN [Lit 0w] ["%62"];
    mk_inst 93 ASSIGN [Lit 0w] ["%423"];
    mk_inst 94 ASSIGN [Var "%62"] ["%424"];
    mk_inst 95 MSTORE [Var "%424"; Var "%423"] [];
    mk_inst 96 ASSIGN [Var "%58"] ["%425"];
    mk_inst 97 MLOAD [Var "%425"] ["%63"];
    mk_inst 98 ASSIGN [Var "%63"] ["%426"];
    mk_inst 99 ASSIGN [Var "%61"] ["%427"];
    mk_inst 100 MSTORE [Var "%427"; Var "%426"] [];
    mk_inst 101 ASSIGN [Lit 32w] ["%64"];
    mk_inst 102 ASSIGN [Lit 0w] ["%428"];
    mk_inst 103 ASSIGN [Var "%64"] ["%429"];
    mk_inst 104 MSTORE [Var "%429"; Var "%428"] [];
    mk_inst 105 JMP [Label "7_dyn_encode_hdr"] []
  ]
End

Definition extcall_post_def:
  extcall_post = [
    mk_inst 1 RETURNDATASIZE [] ["%25"];
    mk_inst 3 ASSIGN [Var "%25"] ["%378"];
    mk_inst 2 ASSIGN [Lit 32w] ["%377"];
    mk_inst 4 GT [Var "%377"; Var "%378"] ["%26"];
    mk_inst 5 ISZERO [Var "%26"] ["%27"];
    mk_inst 6 ASSERT [Var "%27"] [];
    mk_inst 11 ASSIGN [Var "%25"] ["%382"];
    mk_inst 10 ASSIGN [Lit 192w] ["%381"];
    mk_inst 12 XOR [Var "%381"; Var "%382"] ["%29"];
    mk_inst 8 ASSIGN [Var "%25"] ["%380"];
    mk_inst 7 ASSIGN [Lit 192w] ["%379"];
    mk_inst 9 GT [Var "%379"; Var "%380"] ["%28"];
    mk_inst 13 MUL [Var "%28"; Var "%29"] ["%30"];
    mk_inst 14 ASSIGN [Lit 192w] ["%383"];
    mk_inst 15 XOR [Var "%383"; Var "%30"] ["%31"];
    mk_inst 16 ASSIGN [Var "%19"] ["%384"];
    mk_inst 17 ADD [Var "%384"; Var "%31"] ["%32"];
    mk_inst 21 ASSIGN [Var "%32"] ["%387"];
    mk_inst 18 ASSIGN [Lit 32w] ["%385"];
    mk_inst 19 ASSIGN [Var "%19"] ["%386"];
    mk_inst 20 ADD [Var "%386"; Var "%385"] ["%33"];
    mk_inst 22 GT [Var "%33"; Var "%387"] ["%34"];
    mk_inst 23 ISZERO [Var "%34"] ["%35"];
    mk_inst 24 ASSERT [Var "%35"] [];
    mk_inst 34 ASSIGN [Var "%32"] ["%393"];
    mk_inst 25 ASSIGN [Lit 0w] ["%388"];
    mk_inst 26 ASSIGN [Var "%19"] ["%389"];
    mk_inst 27 ADD [Var "%389"; Var "%388"] ["%36"];
    mk_inst 28 MLOAD [Var "%36"] ["%37"];
    mk_inst 29 ASSIGN [Var "%19"] ["%390"];
    mk_inst 30 ADD [Var "%390"; Var "%37"] ["%38"];
    mk_inst 35 ASSIGN [Var "%38"] ["%394"];
    mk_inst 36 GT [Var "%394"; Var "%393"] ["%40"];
    mk_inst 32 ASSIGN [Var "%38"] ["%392"];
    mk_inst 31 ASSIGN [Var "%19"] ["%391"];
    mk_inst 33 GT [Var "%391"; Var "%392"] ["%39"];
    mk_inst 37 OR [Var "%39"; Var "%40"] ["%41"];
    mk_inst 38 ISZERO [Var "%41"] ["%42"];
    mk_inst 39 ASSERT [Var "%42"] [];
    mk_inst 43 ASSIGN [Var "%38"] ["%397"];
    mk_inst 44 MLOAD [Var "%397"] ["%44"];
    mk_inst 46 ASSIGN [Var "%44"] ["%399"];
    mk_inst 45 ASSIGN [Lit 4w] ["%398"];
    mk_inst 47 LT [Var "%398"; Var "%399"] ["%45"];
    mk_inst 48 ISZERO [Var "%45"] ["%46"];
    mk_inst 49 ASSERT [Var "%46"] [];
    mk_inst 57 ASSIGN [Var "%32"] ["%404"];
    mk_inst 51 ASSIGN [Var "%44"] ["%401"];
    mk_inst 50 ASSIGN [Lit 32w] ["%400"];
    mk_inst 52 MUL [Var "%400"; Var "%401"] ["%47"];
    mk_inst 53 ASSIGN [Lit 32w] ["%402"];
    mk_inst 54 ADD [Var "%402"; Var "%47"] ["%48"];
    mk_inst 55 ASSIGN [Var "%38"] ["%403"];
    mk_inst 56 ADD [Var "%403"; Var "%48"] ["%49"];
    mk_inst 58 GT [Var "%49"; Var "%404"] ["%50"];
    mk_inst 59 ISZERO [Var "%50"] ["%51"];
    mk_inst 60 ASSERT [Var "%51"] [];
    mk_inst 76 ASSIGN [Lit 224w] ["%56"];
    mk_inst 85 ASSIGN [Var "%56"] ["%419"];
    mk_inst 84 ASSIGN [Lit 0w] ["%418"];
    mk_inst 86 ADD [Var "%418"; Var "%419"] ["%59"];
    mk_inst 61 ASSIGN [Var "%38"] ["%405"];
    mk_inst 62 MLOAD [Var "%405"] ["%52"];
    mk_inst 63 ASSIGN [Var "%52"] ["%406"];
    mk_inst 0 ASSIGN [Lit 64w] ["%24"];
    mk_inst 41 ASSIGN [Var "%24"] ["%396"];
    mk_inst 40 ASSIGN [Lit 0w] ["%395"];
    mk_inst 42 ADD [Var "%395"; Var "%396"] ["%43"];
    mk_inst 64 ASSIGN [Var "%43"] ["%407"];
    mk_inst 65 MSTORE [Var "%407"; Var "%406"] [];
    mk_inst 67 ASSIGN [Var "%52"] ["%409"];
    mk_inst 66 ASSIGN [Lit 32w] ["%408"];
    mk_inst 68 MUL [Var "%408"; Var "%409"] ["%53"];
    mk_inst 70 ASSIGN [Var "%38"] ["%411"];
    mk_inst 69 ASSIGN [Lit 32w] ["%410"];
    mk_inst 71 ADD [Var "%410"; Var "%411"] ["%54"];
    mk_inst 73 ASSIGN [Var "%43"] ["%413"];
    mk_inst 72 ASSIGN [Lit 32w] ["%412"];
    mk_inst 74 ADD [Var "%412"; Var "%413"] ["%55"];
    mk_inst 75 MCOPY [Var "%55"; Var "%54"; Var "%53"] [];
    mk_inst 78 ASSIGN [Lit 32w] ["%414"];
    mk_inst 77 ASSIGN [Lit 0w] ["%57"];
    mk_inst 79 ASSIGN [Var "%57"] ["%415"];
    mk_inst 80 MSTORE [Var "%415"; Var "%414"] [];
    mk_inst 87 ASSIGN [Var "%57"] ["%420"];
    mk_inst 88 MLOAD [Var "%420"] ["%60"];
    mk_inst 93 ASSIGN [Lit 0w] ["%423"];
    mk_inst 92 ASSIGN [Lit 0w] ["%62"];
    mk_inst 94 ASSIGN [Var "%62"] ["%424"];
    mk_inst 95 MSTORE [Var "%424"; Var "%423"] [];
    mk_inst 82 ASSIGN [Var "%24"] ["%417"];
    mk_inst 81 ASSIGN [Lit 0w] ["%416"];
    mk_inst 83 ADD [Var "%416"; Var "%417"] ["%58"];
    mk_inst 96 ASSIGN [Var "%58"] ["%425"];
    mk_inst 97 MLOAD [Var "%425"] ["%63"];
    mk_inst 98 ASSIGN [Var "%63"] ["%426"];
    mk_inst 89 ASSIGN [Var "%60"] ["%421"];
    mk_inst 90 ASSIGN [Var "%56"] ["%422"];
    mk_inst 91 ADD [Var "%422"; Var "%421"] ["%61"];
    mk_inst 99 ASSIGN [Var "%61"] ["%427"];
    mk_inst 100 MSTORE [Var "%427"; Var "%426"] [];
    mk_inst 102 ASSIGN [Lit 0w] ["%428"];
    mk_inst 101 ASSIGN [Lit 32w] ["%64"];
    mk_inst 103 ASSIGN [Var "%64"] ["%429"];
    mk_inst 104 MSTORE [Var "%429"; Var "%428"] [];
    mk_inst 105 JMP [Label "7_dyn_encode_hdr"] []
  ]
End


Definition builtin_scheduled_def:
  builtin_scheduled =
    (dft_block ["%60"; "%61"]
      <|bb_label := "3_match_97fbf8cc"; bb_instructions := builtin_pre|>)
      .bb_instructions
End

Definition extcall_scheduled_def:
  extcall_scheduled =
    (dft_block ["%63"; "%64"]
      <|bb_label := "6_extcall_cont"; bb_instructions := extcall_pre|>)
      .bb_instructions
End

Theorem builtin_dft_matches_dump =
  EQT_ELIM (EVAL ``builtin_scheduled = builtin_post``);

Theorem extcall_dft_matches_dump =
  EQT_ELIM (EVAL ``extcall_scheduled = extcall_post``);

Definition sunk_dependencies_def:
  sunk_dependencies pre scheduled cut =
    let after_cut =
      case INDEX_FIND 0 (\ins. ins.inst_id = (EL cut pre).inst_id) scheduled of
        NONE => []
      | SOME (i, _) => DROP (SUC i) scheduled in
    FILTER (\j.
      ~operand_only_opcode (EL j pre).inst_opcode /\
      EXISTS (\k. cut <= k) (trial_paths pre j (LENGTH pre)) /\
      MEM (EL j pre).inst_id (MAP (\ins. ins.inst_id) after_cut))
      (COUNT_LIST cut)
End

val anchoring_result =
  REWRITE_RULE [trial_anchoring_check_correct] o EQT_ELIM o EVAL;

Theorem builtin_stop_anchoring =
  anchoring_result
    ``~trial_anchoring_check builtin_pre 64 /\
      trial_anchoring_check builtin_pre 75 /\
      ~trial_anchoring_check builtin_pre 78 /\
      ~trial_anchoring_check builtin_post 66 /\
      trial_anchoring_check builtin_post 71 /\
      ~trial_anchoring_check builtin_post 74``;

Theorem extcall_stop_anchoring =
  anchoring_result
    ``~trial_anchoring_check extcall_pre 33 /\
      trial_anchoring_check extcall_pre 44 /\
      ~trial_anchoring_check extcall_pre 47 /\
      ~trial_anchoring_check extcall_post 35 /\
      trial_anchoring_check extcall_post 40 /\
      ~trial_anchoring_check extcall_post 43``;

Theorem builtin_dft_sunk_dependencies =
  REWRITE_RULE [GSYM builtin_dft_matches_dump]
    (EVAL ``MAP (sunk_dependencies builtin_pre builtin_post) [64; 75; 78]``);

Theorem extcall_dft_sunk_dependencies =
  REWRITE_RULE [GSYM extcall_dft_matches_dump]
    (EVAL ``MAP (sunk_dependencies extcall_pre extcall_post) [33; 44; 47]``);
