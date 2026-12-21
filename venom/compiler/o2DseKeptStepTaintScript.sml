Theory o2DseKeptStepTaint
Ancestors
  ptrTaintMonotonicity taintAgree contextCodegenRel codegenRel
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
