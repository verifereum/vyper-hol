Theory decoderSeamProbe
Ancestors
  abiEncoder vyperCompiler ptrDiscipline rich_list unitShapeDefs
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

Definition probe_block_def:
  probe_block = HD probe_fn.fn_blocks
End

val probe_lookup_eval = EVAL ``lookup_block "entry" probe_fn.fn_blocks``;
val probe_code_eval = EVAL ``probe_block.bb_instructions``;

val probe_step_simps =
  [Once pure_decode_run_def, decode_fault_at_def, pure_decode_opcode_def,
   operand_only_opcode_def, step_inst_base_opcode_eqs, exec_pure1_def,
   exec_pure2_def, bool_to_word_def, eval_operand_def, lookup_var_def, update_var_def,
   finite_mapTheory.FLOOKUP_UPDATE];

Theorem probe_length_untainted:
  lookup_var "src" s = SOME 32w /\
  (!i. 32 <= i /\ i < 64 ==> i NOTIN tn.t_mem) ==>
  op_taint (step_taint (EL 5 probe_block.bb_instructions) s t tn) (Var "%4") = {}
Proof
  simp[probe_code_eval, step_taint_def, op_taint_def, set_var_taint_def,
       out_taint_def, eval_operand_def, mem_word_taint_def, FLOOKUP_UPDATE,
       dimword_def, dimindex_256, pred_setTheory.EXTENSION] >>
  rpt strip_tac >> first_x_assum (qspec_then `x+32` mp_tac) >>
  simp[] >> decide_tac
QED

Theorem probe_one_byte_reverts_relocated[local]:
  lookup_var "src" s = SOME (n2w b) /\
  lookup_var "hi" s = SOME (n2w (b+32)) /\
  lookup_var "%4" s = SOME 1w /\ b+33 < dimword(:256) ==>
  pure_decode_run (DROP 6 probe_block.bb_instructions) s
Proof
  simp_tac (srw_ss()) [probe_code_eval, lookup_var_def] >>
  strip_tac >>
  `b+32 < dimword(:256)` by decide_tac >>
  `b+32+1 < dimword(:256)` by decide_tac >>
  rpt (CHANGED_TAC (asm_simp_tac (srw_ss()) (word_add_n2w :: probe_step_simps))) >>
  simp[LESS_MOD, bool_to_word_def]
QED

Theorem probe_fn_has_no_retpc[local]:
  ~retpc_var probe_fn v
Proof
  rewrite_tac[retpc_var_def] >> strip_tac >>
  drule copy_phi_var_has_seed >> strip_tac >>
  `~MEM RETPC_PARAM (MAP (\i. i.inst_opcode) (fn_insts probe_fn))` by EVAL_TAC >>
  fs[MEM_MAP] >> metis_tac[]
QED

Theorem probe_decode_stop_after_read:
  t.vs_current_bb = "entry" /\ t.vs_inst_idx = 6 /\
  lookup_var "src" t = SOME 32w /\ lookup_var "hi" t = SOME 64w /\
  lookup_var "%4" t = SOME 1w /\
  op_taint tn (Var "src") = {} /\ op_taint tn (Var "hi") = {} /\
  op_taint tn (Var "%4") = {} ==>
  decode_stop (FEMPTY |+ ("src",(32,32)) |+ ("parent",(32,32)) |+
                        ("hi",(32,32))) tn probe_fn t
Proof
  strip_tac >>
  simp[decode_stop_def, in_decode_abort_prefix_def, decode_abort_prefix_at_def,
       decode_prefix_reloc_ok_def, probe_lookup_eval] >>
  simp[EQT_ELIM (EVAL ``probe_fn.fn_blocks = [probe_block]``), probe_code_eval] >>
  conj_tac
  >- (mp_tac (Q.INST [`s` |-> `t`, `b` |-> `32`] probe_one_byte_reverts_relocated) >>
      simp[probe_code_eval, dimword_def, dimindex_256]) >>
  reverse conj_tac >- simp[EVAL ``probe_block``] >>
  map_every qx_gen_tac [`reloc`, `moved`] >> strip_tac >>
  `reloc "src" = reloc "hi"` by
    (qpat_x_assum `!u v b sz. _ ==> reloc u = reloc v`
       (qspecl_then [`"src"`, `"hi"`, `32`, `32`] mp_tac) >>
     simp[FLOOKUP_UPDATE]) >>
  `reloc "hi" + 32 < 2 ** 254` by
    (qpat_x_assum `!v b sz. FLOOKUP _ v = _ ==> _`
       (qspecl_then [`"hi"`, `32`, `32`] mp_tac) >>
     simp[FLOOKUP_UPDATE] >> decide_tac) >>
  `reloc "hi" + 33 < dimword (:256)` by
    (fs[dimword_def, dimindex_256] >> decide_tac) >>
  `(64w : bytes32) + n2w (reloc "hi") - 32w =
     n2w (reloc "hi" + 32)` by
    (REWRITE_TAC [WORD_EQ_SUB_RADD, word_add_n2w] >> AP_TERM_TAC >> decide_tac) >>
  `lookup_var "src" moved = SOME (n2w (reloc "hi")) /\
   lookup_var "hi" moved = SOME (n2w (reloc "hi"+32)) /\
   lookup_var "%4" moved = SOME 1w` by
    (qpat_assum `!v. ~retpc_var _ _ /\ _ ==> _` (fn lookup =>
       map_every (fn name => mp_tac (Q.SPEC name lookup)) [`"src"`, `"hi"`, `"%4"`]) >>
     simp[probe_fn_has_no_retpc, reloc_var_val_def, FLOOKUP_UPDATE,
          WORD_SUB_ADD] >> simp[WORD_ADD_SUB_SYM, WORD_SUB_REFL]) >>
  mp_tac (Q.INST [`s` |-> `moved`, `b` |-> `reloc "hi"`]
                 probe_one_byte_reverts_relocated) >>
  simp[probe_code_eval]
QED

Theorem probe_read_then_stop:
  s.vs_current_bb = "entry" /\ s.vs_inst_idx = 5 /\
  lookup_var "src" s = SOME 32w /\ lookup_var "hi" s = SOME 64w /\
  mload 32 s = 1w /\
  G = FEMPTY |+ ("src",(32,32)) |+ ("parent",(32,32)) |+ ("hi",(32,32)) /\
  inst = EL 5 probe_block.bb_instructions /\ tn = entry_taint ==>
  ?t.
    step_inst_base inst s = OK t /\
    op_taint (step_taint inst s t tn) (Var "%4") = {} /\
    decode_stop (step_prov [] G inst t) (step_taint inst s t tn) probe_fn
      (t with vs_inst_idx := 6)
Proof
  strip_tac >> gvs[] >>
  qexists_tac `update_var "%4" 1w s` >>
  conj_tac
  >- simp[probe_code_eval, step_inst_base_opcode_eqs, exec_read1_def,
           eval_operand_def, dimword_def, dimindex_256] >>
  conj_asm1_tac >- (irule probe_length_untainted >> simp[entry_taint_def]) >>
  simp[step_prov_def, out_prov_def, set_prov_def, probe_code_eval,
       DRESTRICT_FUPDATE] >>
  irule probe_decode_stop_after_read >>
  gvs[step_taint_def, op_taint_def, set_var_taint_def, probe_code_eval,
      entry_taint_def, FLOOKUP_UPDATE, lookup_var_def, update_var_def]
QED
