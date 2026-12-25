Theory functionInlinerScopedGuard
Ancestors functionInlinerContract functionInlinerRestoreContract callLayoutDefs
  contextCodegenRel venomWf words string

Definition inliner_scoped_input_guard_def:
  inliner_scoped_input_guard C <=>
    (!fn bb i j. MEM fn (reachable_ctx C).ctx_functions /\
       MEM bb fn.fn_blocks /\ revert_forward_pair bb i j ==>
       revert_forward_pair
         (bb with bb_instructions := DROP i bb.bb_instructions) 0 (j - i)) /\
    EVERY (\fn.
      inl_restore_discipline fn /\
      LENGTH (fn_entry_insts fn) < dimword (:256) /\
      ~isPREFIX "inl" fn.fn_name /\
      EVERY (\bb. ~isPREFIX "inl" bb.bb_label) fn.fn_blocks /\
      EVERY (\inst.
        EVERY (\v. ~isPREFIX "inl" v) inst.inst_outputs /\
        EVERY (\op. case op of Var v => ~isPREFIX "inl" v | _ => T)
          inst.inst_operands) (fn_insts fn))
      (reachable_ctx C).ctx_functions
End
