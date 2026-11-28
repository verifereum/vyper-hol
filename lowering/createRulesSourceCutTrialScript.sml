Theory createRulesSourceCutTrial
Ancestors
  compileVyper venomPipelineDriver vyperAST venomCompilerTypes compileUnit
  venomExecSemantics venomCallOracleDefs venomState venomInst
  extCallOracle vyperCreate vyperCallOutcome vyperValue vfmExecution
  words list alist integer_word
Libs finite_mapLib computeLib intReduce wordsLib

(* Continue this one edge using the target's own failure snapshot. *)
Theorem exhausted_create_shadow_step:
  inst.inst_outputs = [out] /\ s.vs_outcomes = [] /\
  w2n sz <= 2 * max_code_size /\
  rq = venom_create_request s value offset sz salt ==>
  exec_create inst (s with vs_outcomes := [failed_outcome rq]) value offset sz salt =
    OK (update_var out 0w (s with <|vs_requests := s.vs_requests ++ [rq];
                                    vs_returndata := []|>))
Proof
  strip_tac >> gvs[] >>
  Cases_on `salt` >>
  simp[exec_create_def, venom_create_request_def, venomStateTheory.read_memory_def,
       failed_outcome_def, take_outcome_def, computed_precompile_def,
       record_request_def, adopt_outcome_def, adopt_outcome_deletions_def,
       update_var_def] >>
  simp[venom_state_component_equality]
QED

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset intReduce.add_int_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [fmap_to_alist_FEMPTY, i2w_pos])

val witness = ``
  [FunctionDecl External Nonpayable F F "f" [("t", BaseT AddressT)] [] NoneT
     [Assert (Builtin (BaseT BoolT) (Bop NotEq)
       [Call (BaseT AddressT) (CreateTarget CreateMinimalProxy F F [])
          [Name (BaseT AddressT) "t"; Literal (BaseT (UintT 256)) (IntL 0)] NONE;
        Name (BaseT AddressT) "t"]) AssertBare]]``

val _ = print (thm_to_string (EVAL ``OPTION_MAP
  (\unit. MAP (\f. MAP (\bb. (bb.bb_label,
    MAP (\i. (i.inst_opcode, i.inst_operands, i.inst_outputs)) bb.bb_instructions))
     f.fn_blocks) unit.cu_context.ctx_functions)
  (lower_vyper_runtime_unit ^witness
    (THE (resolve_o1_policy (o1_policy all_capabilities))))``) ^ "\n")
