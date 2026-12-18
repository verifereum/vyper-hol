(* The raw exceptional halt preserves the cursor of the failing instruction. *)
Theory staticWriteExit
Ancestors
  venomInst venomState venomExecSemantics venomRunBounded vyperState words list
  loweringStateRelDefs[qualified,ignore_grammar]
  venomExecProofs[qualified] venomFnInstsProofs[qualified]

Definition static_write_instruction_def:
  static_write_instruction inst s <=>
    s.vs_call_ctx.cc_static /\
    ?operands. eval_operands inst.inst_operands s = SOME operands /\
      (MEM inst.inst_opcode [SSTORE; TSTORE; LOG; SELFDESTRUCT; CREATE; CREATE2] \/
       inst.inst_opcode = CALL /\ LENGTH operands = 7 /\ EL 2 operands <> 0w)
End

Definition static_write_abort_at_def:
  static_write_abort_at ctx result inst reached <=>
    result = Abort ExHalt_abort (halt_state (set_returndata [] reached)) /\
    static_write_instruction inst reached /\
    ?func bb.
      MEM func ctx.ctx_functions /\
      lookup_block reached.vs_current_bb func.fn_blocks = SOME bb /\
      get_instruction bb reached.vs_inst_idx = SOME inst
End

Definition static_write_result_ok_def:
  static_write_result_ok ctx (res : 'a + exception) r <=>
    ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) ==>
    !inst reached. static_write_abort_at ctx r inst reached ==>
      res = INR (Error (RuntimeError
        (if inst_create_size_ok inst reached then "write in static context"
         else "create initcode too large")))
End

Definition static_write_request_agreement_def:
  static_write_request_agreement H target ctx rqs r <=>
    ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) ==>
    !inst reached. static_write_abort_at ctx r inst reached ==>
      LIST_REL (loweringStateRelDefs$request_agree H target)
        rqs reached.vs_requests
End

Theorem static_write_abort_at_cursor:
  ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) /\
  MEM fn ctx.ctx_functions /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  static_write_abort_at ctx
    (Abort ExHalt_abort (halt_state (set_returndata [] s))) other reached ==>
  other = inst /\ s.vs_call_ctx.cc_static /\
  reached.vs_requests = s.vs_requests /\
  (!op. eval_operand op reached = eval_operand op s)
Proof
  strip_tac >>
  qpat_x_assum `static_write_abort_at _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [static_write_abort_at_def]) >>
  gs[] >>
  Q.SUBGOAL_THEN
    `reached.vs_current_bb = s.vs_current_bb /\
      reached.vs_inst_idx = s.vs_inst_idx /\
      reached.vs_call_ctx = s.vs_call_ctx /\
      reached.vs_vars = s.vs_vars /\ reached.vs_labels = s.vs_labels /\
      reached.vs_requests = s.vs_requests` ASSUME_TAC
  >- (qpat_x_assum `halt_state _ = halt_state _` mp_tac >>
      simp[halt_state_def, set_returndata_def, venom_state_component_equality]) >>
  Q.SUBGOAL_THEN
    `!f b. lookup_block s.vs_current_bb f.fn_blocks = SOME b ==>
       MEM s.vs_current_bb (fn_labels f)` ASSUME_TAC
  >- (simp[fn_labels_def, MEM_MAP] >>
      metis_tac[venomExecProofsTheory.lookup_block_MEM,
                venomExecProofsTheory.lookup_block_label]) >>
  Q.SUBGOAL_THEN `func = fn` SUBST_ALL_TAC
  >- metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_unique] >>
  gvs[static_write_instruction_def] >>
  Cases >> simp[eval_operand_def, lookup_var_def]
QED

Theorem static_write_result_ok_inr:
  static_write_result_ok ctx (INR exc) r <=>
  (ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) ==>
   !inst reached. static_write_abort_at ctx r inst reached ==>
     exc = Error (RuntimeError
       (if inst_create_size_ok inst reached then "write in static context"
        else "create initcode too large")))
Proof
  simp[static_write_result_ok_def]
QED

Theorem static_write_result_ok_non_create_cursor:
  MEM func ctx.ctx_functions /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  i.inst_opcode <> CREATE /\ i.inst_opcode <> CREATE2 ==>
  static_write_result_ok ctx (INR (Error (RuntimeError "write in static context")))
    (Abort ExHalt_abort (halt_state (set_returndata [] s)))
Proof
  strip_tac >> simp[static_write_result_ok_inr] >> rpt strip_tac >>
  drule_all static_write_abort_at_cursor >> strip_tac >>
  gvs[inst_create_size_ok_def]
QED

Theorem static_write_result_ok_map:
  (!exc. f (INR exc) = INR exc) /\ static_write_result_ok ctx res r ==>
  static_write_result_ok ctx (f res) r
Proof
  simp[static_write_result_ok_def] >> metis_tac[]
QED

Theorem static_write_exit_non_exhalt[simp]:
  (static_write_result_ok ctx res (OK s) /\
   static_write_result_ok ctx res (Abort Revert_abort s) /\
   static_write_result_ok ctx res (Halt s) /\
   static_write_result_ok ctx res (IntRet vals s)) /\
  (static_write_request_agreement H target ctx rqs (OK s) /\
   static_write_request_agreement H target ctx rqs (Abort Revert_abort s) /\
   static_write_request_agreement H target ctx rqs (Halt s) /\
   static_write_request_agreement H target ctx rqs (IntRet vals s))
Proof
  simp[static_write_result_ok_def, static_write_request_agreement_def,
       static_write_abort_at_def]
QED

Theorem static_write_request_agreement_abort:
  LIST_REL (loweringStateRelDefs$request_agree H target) rqs stopped.vs_requests ==>
  static_write_request_agreement H target ctx rqs (Abort a stopped)
Proof
  rw[static_write_request_agreement_def, static_write_abort_at_def] >>
  fs[halt_state_def, set_returndata_def]
QED

Theorem static_write_exit_nonwriting_cursor:
  MEM fn ctx.ctx_functions /\
  lookup_block stopped.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb stopped.vs_inst_idx = SOME i /\
  ~MEM i.inst_opcode [SSTORE; TSTORE; LOG; SELFDESTRUCT; CREATE; CREATE2; CALL] ==>
  static_write_result_ok ctx res (Abort ExHalt_abort stopped) /\
  static_write_request_agreement H target ctx rqs (Abort ExHalt_abort stopped)
Proof
  strip_tac >>
  `ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions)) ==>
   !inst reached. ~static_write_abort_at ctx (Abort ExHalt_abort stopped) inst reached` by
    (rpt strip_tac >>
     qpat_x_assum `static_write_abort_at _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [static_write_abort_at_def]) >>
     `reached.vs_current_bb = stopped.vs_current_bb /\
      reached.vs_inst_idx = stopped.vs_inst_idx` by
        fs[halt_state_def,set_returndata_def] >>
     `!f b. lookup_block stopped.vs_current_bb f.fn_blocks = SOME b ==>
        MEM stopped.vs_current_bb (fn_labels f)` by
       (simp[fn_labels_def, MEM_MAP] >>
        metis_tac[venomExecProofsTheory.lookup_block_MEM,
                  venomExecProofsTheory.lookup_block_label]) >>
     `func = fn` by metis_tac[venomFnInstsProofsTheory.all_distinct_flat_map_unique] >>
     gvs[static_write_instruction_def]) >>
  simp[static_write_result_ok_def,static_write_request_agreement_def]
QED
