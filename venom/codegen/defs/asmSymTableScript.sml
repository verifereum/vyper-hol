Theory asmSymTable
Ancestors
  asmSymOwnCode asmSymSem asmSem asmWf symbolResolve

(* The jump-table slots of the data part of a program: for each
   AsmDataLabel, its section header, its byte offset from that header and
   its label, in program order. *)
Definition data_label_slots_def:
  data_label_slots h k [] = [] /\
  data_label_slots h k (AsmDataHeader h' :: rest) = data_label_slots h' 0 rest /\
  data_label_slots h k (AsmDataItem bs :: rest) =
    data_label_slots h (k + LENGTH bs) rest /\
  data_label_slots h k (AsmDataLabel l :: rest) =
    (h,k,l) :: data_label_slots h (k + symbol_size) rest /\
  data_label_slots h k (_ :: rest) = data_label_slots h k rest
End

(* A word read out of a jump table names the label of the first slot whose
   bytes it holds.  Both programs of a finalizer share the data part and
   the data environment, so they resolve a word to the same label. *)
Definition sym_table_dest_def:
  sym_table_dest p (env : string |-> byte list) (w : bytes32) =
    if w2n w < 2 ** (8 * symbol_size) then
      case FILTER (\(h,k,l). h IN FDOM env /\
                    TAKE symbol_size (DROP k (env ' h)) =
                    DROP (32 - symbol_size) (word_to_bytes w T))
                  (data_label_slots "" 0 (FILTER is_data_inst p)) of
        [] => NONE
      | (h,k,l) :: _ => INDEX_OF (AsmLabel l) p
    else NONE
End

(* JUMP to a word goes through the tables; to a label value as before. *)
Definition sym_jump_tbl_def:
  sym_jump_tbl p env ss =
    case ss.sym_stack of
      Val w :: stk =>
        (case sym_table_dest p env w of
           SOME pc => SymOK (ss with <| sym_base := ss.sym_base with
                                          as_pc := pc;
                                        sym_stack := stk |>)
         | NONE => SymBad "jump target")
    | _ => sym_jump p ss
End

Definition sym_step_own_tbl_def:
  sym_step_own_tbl p env own inst ss =
    if inst = AsmOp "JUMP" then sym_jump_tbl p env ss
    else sym_step_own p env own inst ss
End

Definition sym_run_own_tbl_def:
  sym_run_own_tbl p env own (fuel:num) ss =
    if fuel = 0 then SymError "out of fuel"
    else if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else
      case sym_step_own_tbl p env own (EL ss.sym_base.as_pc p) ss of
        SymOK ss' => sym_run_own_tbl p env own (fuel - 1) ss'
      | r => r
Termination
  WF_REL_TAC `measure (\(_, _, _, fuel, _). fuel)`
End

Definition sym_steps_own_tbl_def:
  sym_steps_own_tbl p env own 0 ss = SymOK ss /\
  sym_steps_own_tbl p env own (SUC n) ss =
    if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else
      case sym_step_own_tbl p env own (EL ss.sym_base.as_pc p) ss of
        SymOK ss' => sym_steps_own_tbl p env own n ss'
      | r => r
End

(* asm_static_wf without the AsmDataLabel ban: a data label names a defined
   symbol (a code label or a data-section header), as checked by the
   assembler. *)
Definition asm_static_wf_tbl_def:
  asm_static_wf_tbl p <=>
    asm_labels_unique p /\
    (!l. MEM (AsmLabel l) p ==> ~MEM (AsmDataHeader l) p) /\
    (!l. MEM l (asm_label_refs p) ==>
         MEM (AsmLabel l) p \/ MEM (AsmDataHeader l) p) /\
    asm_data_at_end p /\
    asm_encoding_wf p /\
    (!i. i < LENGTH p /\ is_data_inst (EL i p) ==>
         ?j l. j <= i /\ EL j p = AsmDataHeader l)
End

(* No two data sections share a header.  codegen_assembly's asm_symbols_ok
   gives it for codegen output (asm_symbols_ok_distinct); a finalizer keeps
   the data part, so the final program has it too.  Not part of
   asm_static_wf_tbl: asm_static_wf does not imply it. *)
Definition data_headers_distinct_def:
  data_headers_distinct p <=>
    !i j h. i < LENGTH p /\ j < LENGTH p /\
            EL i p = AsmDataHeader h /\ EL j p = AsmDataHeader h ==> i = j
End

Definition label_disciplined_own_tbl_def:
  label_disciplined_own_tbl env own p s <=>
    asm_static_wf_tbl p /\
    !fuel msg. sym_run_own_tbl p env own fuel (sym_init s) <> SymBad msg
End

Definition asm_refines_own_tbl_def:
  asm_refines_own_tbl p p' <=>
    asm_static_wf_tbl p ==>
    asm_static_wf_tbl p' /\
    FILTER is_data_inst p' = FILTER is_data_inst p /\
    !env own s fuel.
      sym_terminal (sym_run_own_tbl p env own fuel (sym_init s)) ==>
      ?fuel'. sym_result_rel (sym_run_own_tbl p env own fuel (sym_init s))
                             (sym_run_own_tbl p' env own fuel' (sym_init s))
End

Definition finalizer_correct_own_tbl_def:
  finalizer_correct_own_tbl (f : assembly_finalizer) <=>
    !rp p p'. f rp p = SOME p' ==> asm_refines_own_tbl p p'
End
