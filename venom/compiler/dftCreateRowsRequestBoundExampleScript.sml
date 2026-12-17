Theory dftCreateRowsRequestBoundExample
Ancestors
  dftCreateHaltBlockProbe dftGasOracleDefs venomCallOracleDefs extCallOracle
  dftDefs venomExecSemantics venomInst venomState list words
Libs
  wordsLib

val insts = ``
  [HD probe_d; mk_inst 9 CREATE [Lit 0w; Lit 0w; Lit 0w] ["created_again"]]
    ++ TL probe_d
``;
val source = ``probe_fn ^insts``;
val target = ``dft_fn ^source``;
val bb = ``probe_bb ^insts``;
val initial = ``probe_initial F``;
val earlier_request = ``venom_create_request ^initial 1w 0w 0w NONE``;
val request = ``venom_create_request ^initial 0w 0w 0w NONE``;
val first_outcome = ``failed_outcome ^request with co_returnData := [11w]``;
val second_outcome = ``failed_outcome ^request with co_returnData := [22w]``;
val full = ``^initial with <|
    vs_requests := [^earlier_request];
    vs_outcomes := [^first_outcome; ^second_outcome]|>``;
val clipped = ``^full with vs_outcomes := TAKE (2 - LENGTH (^full).vs_requests) (^full).vs_outcomes``;

fun check label proposition =
  let val result = rhs (concl (EVAL proposition)) in
    print (label ^ ": " ^ term_to_string result ^ "\n");
    if aconv result T then () else raise Fail label
  end;

val () = check "target read is first"
  ``(HD (HD (^target).fn_blocks).bb_instructions).inst_id = 1``;

val () = check "full source reaches the same read after consuming two outcomes"
  ``case block_step ^bb ^full of
      (OK u, F) =>
        (case block_step ^bb u of
           (OK v, F) => LENGTH v.vs_requests = 3 /\ v.vs_outcomes = [] /\
                         get_instruction ^bb v.vs_inst_idx = SOME (EL 1 probe_d)
         | _ => F)
    | _ => F``;

val () = check "clip leaves one outcome and the second source CREATE halts"
  ``case block_step ^bb ^clipped of
      (OK u, F) =>
        (^clipped).vs_outcomes = [^first_outcome] /\
        LENGTH u.vs_requests = 2 /\ u.vs_outcomes = [] /\
        (case block_step ^bb u of
           (Abort ExHalt_abort v, T) => LENGTH v.vs_requests = 2
         | _ => F)
    | _ => F``;
