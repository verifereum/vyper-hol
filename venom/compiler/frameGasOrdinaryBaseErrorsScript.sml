Theory frameGasOrdinaryBaseErrors
Ancestors
  gasOracleReplay venomExecSemantics venomState list

(* Once we ask whether a result is Error e, success payloads are irrelevant. *)
Theorem gas_primitive_error_replay[local]:
  (exec_pure1 f i (s with vs_gas_readings := zs) = Error e <=>
   exec_pure1 f i s = Error e) /\
  (exec_pure2 g i (s with vs_gas_readings := zs) = Error e <=>
   exec_pure2 g i s = Error e) /\
  (exec_pure3 h i (s with vs_gas_readings := zs) = Error e <=>
   exec_pure3 h i s = Error e) /\
  (exec_read0 r i (s with vs_gas_readings := zs) = Error e <=>
   exec_read0 r i s = Error e) /\
  (exec_read1 q i (s with vs_gas_readings := zs) = Error e <=>
   exec_read1 q i s = Error e) /\
  (exec_write2 w i (s with vs_gas_readings := zs) = Error e <=>
   exec_write2 w i s = Error e) /\
  (exec_alloca i (s with vs_gas_readings := zs) sz = Error e <=>
   exec_alloca i s sz = Error e)
Proof
  simp[exec_pure1_def, exec_pure2_def, exec_pure3_def,
       exec_read0_def, exec_read1_def, exec_write2_def, exec_alloca_def,
       AllCaseEqs(), pairTheory.ELIM_UNCURRY]
QED

(* Select only the dispatch equation for the opcode in the assumption. *)
val ordinary_opcode_eqs = let
  fun key th = rhs (fst (dest_imp (snd (strip_forall (concl th)))))
in map (fn th => (key th, th)) (CONJUNCTS step_inst_base_opcode_eqs) end;

fun rewrite_ordinary_opcode eq = let
  val (_, th) = valOf (List.find
    (fn (key, _) => aconv key (rhs (concl eq))) ordinary_opcode_eqs)
in PURE_ONCE_REWRITE_TAC [MATCH_MP th eq] end;

Theorem gas_base_ordinary_error_replay:
  i.inst_opcode <> GAS /\
  ~MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  step_inst_base i s = Error e ==>
  step_inst_base i (s with vs_gas_readings := zs) = Error e
Proof
  Cases_on `i.inst_opcode` >> simp[] >>
  qpat_assum `i.inst_opcode = _` rewrite_ordinary_opcode >>
  simp[gas_primitive_error_replay] >>
  simp[AllCaseEqs(), pairTheory.ELIM_UNCURRY] >>
  simp[gas_primitive_error_replay]
QED
