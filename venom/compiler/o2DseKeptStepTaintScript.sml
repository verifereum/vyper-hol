Theory o2DseKeptStepTaint
Ancestors
  o2DseStepTaintMono taintAgree contextCodegenRel codegenRel
  extCallOracle ptrDiscipline venomState pred_set finite_map list

Overload taint_below_free =
  ``\F tn' tn.
      tn'.t_mem SUBSET tn.t_mem UNION F /\
      (!v. op_taint tn' (Var v) SUBSET op_taint tn (Var v)) /\
      tn'.t_stor SUBSET tn.t_stor /\ tn'.t_trans SUBSET tn.t_trans /\
      tn'.t_imm SUBSET tn.t_imm``

(* (b)'s conclusion, verbatim the read premise of taint_agree_step_base. *)
Overload dse_reads_none =
  ``\F inst s.
      !off len i. MEM (off,len) (source_memory_read_ranges inst s) /\
                  off <= i /\ i < off + len ==> i NOTIN F``

fun bool_statement tm =
  if type_of tm = bool then tm else raise Fail "statement is not a bool"

(* (a).  By taint_ok, step_taint evaluates only operands untainted in tn;
   MUL's tainted factor only selects the other operand's taint, which is
   empty in tg by the var-taint order. *)
val step_taint_state_agree_statement = bool_statement
  ``(!op. MEM op inst.inst_operands ==>
          (eval_operand op t = NONE <=> eval_operand op s = NONE)) /\
    (!op. MEM op inst.inst_operands /\ op_taint tn op = {} ==>
          eval_operand op t = eval_operand op s) /\
    taint_ok fn tn inst s /\
    (!v. op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
    source_memory_write_ranges inst t = source_memory_write_ranges inst s /\
    LENGTH t'.vs_returndata = LENGTH s'.vs_returndata /\
    FDOM t.vs_allocas = FDOM s.vs_allocas /\ t'.vs_allocas = s'.vs_allocas /\
    t.vs_fmp = s.vs_fmp /\ t'.vs_fmp = s'.vs_fmp /\
    t.vs_call_ctx.cc_static = s.vs_call_ctx.cc_static /\
    t.vs_outcomes = s.vs_outcomes /\ t'.vs_outcomes = s'.vs_outcomes /\
    (t'.vs_requests = t.vs_requests <=> s'.vs_requests = s.vs_requests) /\
    (s'.vs_requests <> s.vs_requests ==>
     (computed_precompile (LAST t'.vs_requests) <=>
      computed_precompile (LAST s'.vs_requests))) ==>
    step_taint inst t t' tg = step_taint inst s s' tg``

(* The pairing step using (a) and (b): a kept non-INVOKE step.  The second
   taint_agree is what taint_agree_step_base gives with X = F, from (b).
   (a)'s premises come from the two taint_agree's, taint_ok and
   step_inst_base_requests_prefix (dftGasRequestObservation); then (a) at
   tg = tn', step_taint_mono, and (b) for the bytes MLOAD, ILOAD and MCOPY
   read. *)
val dse_pair_kept_step_ghost_statement = bool_statement
  ``taint_agree dyn D Fr tn s t /\
    step_inst_base inst s = OK s' /\ step_inst_base inst t = OK t' /\
    taint_agree dyn D Fr (step_taint inst s s' tn) s' t' /\
    inst.inst_opcode <> INVOKE /\
    taint_ok fn tn inst s /\
    taint_below_free Fr tn' tn /\
    dse_reads_none Fr inst s ==>
    taint_below_free Fr (step_taint inst t t' tn') (step_taint inst s s' tn)``
