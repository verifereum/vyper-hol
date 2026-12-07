(* Compiler action and instruction list for the condition block of a For. *)
Theory forIterCondition
Ancestors
  stmtLowering compileEnv emitHelper context venomInst vyperSubscriptOverlap
Libs
  monadsyntax

Definition array_iter_rereads_length_def:
  array_iter_rereads_length c bd loc stmts =
    case bd of
      Fixed _ => F
    | Dynamic _ => is_slot_addressed loc /\
                   stmts_contain_writeable_call c.ce_modules stmts
End

Definition iter_condition_def:
  iter_condition ce loc reread arr idx lenop ex bl =
    do at_end <- emit_op EQ [Var idx; lenop];
       done_op <- (if reread then
          do cur_len <- compile_ptr_load ce.ce_is_ctor ce.ce_imm_alloca loc arr;
             in_bounds <- emit_op LT [Var idx; cur_len];
             past_end <- emit_op ISZERO [in_bounds];
             emit_op OR [at_end; past_end]
          od
        else return at_end);
       emit_inst JNZ [done_op; Label ex; Label bl] []
    od
End

Definition iter_checked_prefix_def:
  iter_checked_prefix tr id name arr idx lenop =
    [mk_inst id EQ [Var idx;lenop] [name 0];
     mk_inst (id + 1) (if tr then TLOAD else SLOAD) [arr] [name 1];
     mk_inst (id + 2) LT [Var idx;Var (name 1)] [name 2];
     mk_inst (id + 3) ISZERO [Var (name 2)] [name 3];
     mk_inst (id + 4) OR [Var (name 0);Var (name 3)] [name 4]]
End

Definition iter_condition_insts_def:
  iter_condition_insts tr reread next_id next_var arr idx lenop done_var ex bl =
    (if reread then
       iter_checked_prefix tr (next_id - 6)
         (λi. STRING #"%" (toString (next_var - 5 + i))) arr idx lenop
     else [mk_inst (next_id - 2) EQ [Var idx;lenop] [done_var]]) ++
    [mk_inst (next_id - 1) JNZ [Var done_var;Label ex;Label bl] []]
End

Theorem array_iter_rereads_length_nonslot[simp]:
  ~is_slot_addressed loc ==> ~array_iter_rereads_length c bd loc stmts
Proof
  Cases_on `bd` >> simp[array_iter_rereads_length_def]
QED
