Theory decoderSeamProbe
Ancestors
  abiEncoder vyperCompiler ptrDiscipline
  decodeAbortDefs venomState venomInst venomExecSemantics venomLayout
  compileEnv finite_map words arithmetic list

Definition probe_fn_def:
  probe_fn =
    let (_,start) = compile_abi_decode_ptr_bound (Var "src") (Var "parent")
                      (Var "hi") (initial_compile_state "entry");
        (_,last) = compile_abi_decode_to_buf (Var "dst") (Var "src")
                     MLOAD (Lit 0w) (Var "hi") (DecBytestring 1) start
    in mk_raw_function "entry"
      [<|bb_label := "entry"; bb_instructions := last.cs_current_insts|>]
End

Definition probe_state_def:
  probe_state = mstore 32 1w (init_venom_state "entry") with <|
    vs_vars := FEMPTY |+ ("src",32w) |+ ("parent",32w) |+
               ("hi",64w) |+ ("dst",128w);
    vs_allocas := FEMPTY |+ (0,(0,64)) |+ (1,(64,64)) |+ (2,(128,64));
    vs_alloca_next := 192|>
End

Definition probe_taint_def:
  probe_taint = <|t_mem := {63}; t_var := FEMPTY; t_stor := {};
                   t_trans := {}; t_imm := {}|>
End

Definition probe_prov_def:
  probe_prov = FEMPTY |+ ("src",(0,64)) |+ ("parent",(0,64)) |+
                ("hi",(0,64)) |+ ("dst",(128,64))
End

Definition probe_run_def:
  (probe_run [] s tn = SOME (s,tn)) /\
  (probe_run (i::is) s tn =
    case step_inst_base i s of
      OK t => probe_run is (t with vs_inst_idx := SUC s.vs_inst_idx)
                            (step_taint i s t tn)
    | _ => NONE)
End

Definition probe_block_def:
  probe_block = HD probe_fn.fn_blocks
End

Definition probe_cut_def:
  probe_cut =
    THE (probe_run (TAKE 6 probe_block.bb_instructions) probe_state probe_taint)
End

Theorem probe_reaches_length_check:
  probe_run (TAKE 6 probe_block.bb_instructions) probe_state probe_taint =
    SOME probe_cut /\
  (FST probe_cut).vs_current_bb = "entry" /\
  (FST probe_cut).vs_inst_idx = 6 /\
  (EL 6 probe_block.bb_instructions).inst_opcode = GT /\
  lookup_var "%4" (FST probe_cut) = SOME 1w /\
  in_decode_abort_prefix probe_fn (FST probe_cut) /\
  ~pure_decode_run (DROP 6 probe_block.bb_instructions)
    (update_var "%4" 0w (FST probe_cut))
Proof
  rpt conj_tac >> EVAL_TAC
QED

Theorem probe_length_is_tainted:
  op_taint (SND probe_cut) (Var "%4") <> {}
Proof
  simp[EVAL ``op_taint (SND probe_cut) (Var "%4")``,
       mem_word_taint_def, EXTENSION] >>
  qexists_tac `31` >> simp[]
QED
