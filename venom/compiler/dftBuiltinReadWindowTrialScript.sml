Theory dftBuiltinReadWindowTrial
Ancestors
  dftReadWindowAnchorTrial dftDefs decodeAbortDefs venomInst list rich_list relation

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

Definition builtin_prefixed_def:
  builtin_prefixed = <|
    bb_label := "3_match_97fbf8cc";
    bb_instructions :=
      mk_inst 900 GAS [] ["g900"] ::
      mk_inst 901 SSTORE [Lit 0w; Var "g900"] [] :: builtin_pre
  |>
End

Theorem builtin_dft_schedule =
  EVAL ``(dft_block [] builtin_prefixed).bb_instructions``;

Theorem builtin_dft_order =
  REWRITE_RULE [GSYM builtin_dft_schedule]
    (EVAL (rhs (concl builtin_dft_schedule) |>
       (fn schedule => subst [``is:instruction list`` |-> schedule]
           ``MAP (\i. i.inst_id) is``)));


Triviality writes_between_slice:
  writes_between insts v lo hi <=>
  EXISTS (\i. MEM v i.inst_outputs) (TAKE (hi - lo) (DROP lo insts))
Proof
  simp[writes_between_def, EXISTS_MEM] >>
  eq_tac >> strip_tac
  >- (qexists_tac `EL i insts` >> simp[] >>
      ONCE_REWRITE_TAC [MEM_EL] >> qexists_tac `i - lo` >>
      `i - lo < hi - lo /\ i - lo < LENGTH insts - lo /\
       i - lo + lo = i` by decide_tac >>
      simp[LENGTH_TAKE_EQ, EL_TAKE, EL_DROP, arithmeticTheory.MIN_DEF]) >>
  qpat_x_assum `MEM _ (TAKE _ _)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `_ = EL j (TAKE _ _)` >>
  `j < hi - lo /\ j < LENGTH insts - lo` by
    fs[LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF] >>
  qexists_tac `j + lo` >>
  `j + lo < LENGTH insts /\ lo <= j + lo /\ j + lo < hi` by decide_tac >>
  gvs[EL_TAKE, EL_DROP]
QED

Triviality pure_dda_step_operands:
  pure_dda_step insts i j <=>
  j < i /\ i < LENGTH insts /\
  pure_decode_opcode (EL j insts).inst_opcode /\
  EXISTS (\v. MEM (Var v) (EL i insts).inst_operands /\
              ~writes_between insts v (SUC j) i) (EL j insts).inst_outputs
Proof
  simp[pure_dda_step_def, EXISTS_MEM]
QED

Triviality anchored_window_checks:
  read_window_anchored insts k m <=>
  k < m /\ m < LENGTH insts /\
  MEM (EL k insts).inst_opcode [MLOAD; ILOAD; SHA3] /\
  (EL m insts).inst_opcode = ASSERT /\
  EVERY (\p.
    (pure_decode_opcode (EL p insts).inst_opcode \/
     (EL p insts).inst_opcode = ASSERT) /\
    EVERY (\op. case op of Var v =>
      writes_between insts v k p \/ anchored_before insts k p v
      | _ => T) (EL p insts).inst_operands)
    (GENLIST (\j. SUC k + j) (m - k))
Proof
  `!p. (?j. j < m - k /\ p = j + SUC k) <=> k < p /\ p <= m` by
    (gen_tac >> eq_tac >> strip_tac
     >- decide_tac >>
     qexists_tac `p - SUC k` >> decide_tac) >>
  Cases_on `m < LENGTH insts` >> simp[read_window_anchored_def, EVERY_MEM, MEM_GENLIST] >>
  rpt (AP_TERM_TAC ORELSE AP_THM_TAC) >>
  simp[FUN_EQ_THM] >> rpt gen_tac >>
  Cases_on `k < p /\ p <= m` >> simp[] >>
  `!v. writes_between insts v k p <=>
    ?i. k <= i /\ i < p /\ MEM v (EL i insts).inst_outputs` by
    (simp[writes_between_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS,
                                          arithmeticTheory.LESS_TRANS]) >>
  `(!v. MEM (Var v) (EL p insts).inst_operands ==>
      writes_between insts v k p \/ anchored_before insts k p v) <=>
    (!op. MEM op (EL p insts).inst_operands ==>
      case op of Var v =>
        writes_between insts v k p \/ anchored_before insts k p v
        | _ => T)` suffices_by simp[] >>
  eq_tac >> strip_tac
  >- (Cases >> simp[]) >>
  gen_tac >> first_x_assum (qspec_then `Var v` mp_tac) >> simp[]
QED

fun num n = numSyntax.term_of_int n;

fun concrete_window_tac (asms, goal) =
  (REWRITE_TAC [window_dep_step_def, pure_dda_step_operands, writes_between_slice,
                pure_decode_opcode_def, operand_only_opcode_def,
                builtin_prefixed_def, builtin_pre_def, builtin_dft_schedule,
                mk_inst_def] >> EVAL_TAC) (asms, goal);

fun dependency_path_tac path =
  case path of
    [_] => simp[]
  | _ :: (tail as next :: _) =>
      irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >>
      EXISTS_TAC (num next) >>
      conj_tac >- concrete_window_tac >>
      dependency_path_tac tail
  | [] => NO_TAC;

fun anchor_use_tac path =
  irule (CONJUNCT1 anchored_before_rules) >>
  EXISTS_TAC (num (hd path)) >>
  EXISTS_TAC (num (List.last path)) >>
  rpt conj_tac >>
  TRY (concrete_window_tac >> NO_TAC) >>
  dependency_path_tac path;

Triviality builtin_prefixed_external:
  anchored_before builtin_prefixed.bb_instructions 77 88 "%35" /\
  anchored_before builtin_prefixed.bb_instructions 77 90 "%23"
Proof
  conj_tac
  >- anchor_use_tac [77,76] >>
  anchor_use_tac [72,71,70,69,67]
QED

Triviality builtin_scheduled_external:
  anchored_before (dft_block [] builtin_prefixed).bb_instructions 73 79 "%23" /\
  anchored_before (dft_block [] builtin_prefixed).bb_instructions 73 85 "%35"
Proof
  conj_tac
  >- anchor_use_tac [71,70,69,65,57] >>
  anchor_use_tac [73,72]
QED

Theorem builtin_prefixed_anchors:
  read_window_anchored builtin_prefixed.bb_instructions 77 82 /\
  read_window_anchored builtin_prefixed.bb_instructions 77 93
Proof
  REWRITE_TAC [anchored_window_checks] >>
  concrete_window_tac >>
  REWRITE_TAC [CONV_RULE EVAL (REWRITE_RULE [builtin_prefixed_def, builtin_pre_def, mk_inst_def]
                 builtin_prefixed_external)]
QED

Theorem builtin_scheduled_anchors:
  read_window_anchored (dft_block [] builtin_prefixed).bb_instructions 73 78 /\
  read_window_anchored (dft_block [] builtin_prefixed).bb_instructions 73 89
Proof
  REWRITE_TAC [anchored_window_checks] >>
  concrete_window_tac >>
  REWRITE_TAC [REWRITE_RULE [builtin_dft_schedule] builtin_scheduled_external]
QED

fun read_feeds_tac path =
  REWRITE_TAC [read_feeds_def] >>
  EXISTS_TAC (num (List.last path)) >> qexists_tac `"%41"` >>
  rpt conj_tac >>
  TRY (concrete_window_tac >> NO_TAC) >>
  dependency_path_tac path;

Theorem builtin_prefixed_feeds:
  read_feeds builtin_prefixed.bb_instructions 77 82 /\
  read_feeds builtin_prefixed.bb_instructions 77 93
Proof
  conj_tac
  >- read_feeds_tac [82,81,80,79] >>
  read_feeds_tac [93,92,91,89,87,85,84]
QED

Theorem builtin_scheduled_feeds:
  read_feeds (dft_block [] builtin_prefixed).bb_instructions 73 78 /\
  read_feeds (dft_block [] builtin_prefixed).bb_instructions 73 89
Proof
  conj_tac
  >- read_feeds_tac [78,77,76,74] >>
  read_feeds_tac [89,88,87,86,84,82,80]
QED
