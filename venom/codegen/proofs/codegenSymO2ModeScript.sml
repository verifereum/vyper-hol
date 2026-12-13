Theory codegenSymO2Mode
Ancestors
  codegenSymO2Rel asmSymTable asmSpliceOwn asmSplice asmSymBridge
  fnFrameSymbolicPrefix fnPlanPlaceRevertPostamble o2DataLayout
  venomCompilerWf symbolResolve

(* As on the count head (1de0ac6049); not yet on main. *)
Definition op_kind_ok_at_def:
  op_kind_ok_at ShapeO1 fn ret op sv = op_kind_ok fn ret op sv /\
  op_kind_ok_at ShapeO2 fn ret op sv =
    (op = dead_stack_marker \/
    case op of
      Lit _ => (?w. sv = Val w)
    | Label l => sv = Lab l 0
    | Var x =>
        if retpc_var fn x then sv = Lab ret 0
        else if (?l z. data_ptr_var fn l z x) then
          (?l z d. data_ptr_var fn l z x /\ (z ==> d = 0) /\
                   d < dimword (:256) /\ sv = Lab l d)
        else (?w. sv = Val w))
End

(* The count head put this in codegenSymRel; here it stays out of the O1
   theory. *)
Definition sym_kinds_ok_for_def:
  sym_kinds_ok_for kind cp srest ps ss <=>
    (?top. ss.sym_stack = top ++ srest /\
           LIST_REL kind (REVERSE ps.ps_stack) top) /\
    (!op off. FLOOKUP ps.ps_spilled op = SOME off ==>
       ?sv. kind op sv /\ mem_sval_at ss.sym_mem_labels off sv) /\
    (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
End

Definition sym_kinds_ok_at_def:
  sym_kinds_ok_at lvl cp fn ret srest ps ss <=>
    sym_kinds_ok_for (op_kind_ok_at lvl fn ret) cp srest ps ss
End

(* G2.  O2 has no non-own mode: its F instance is false, so a
   mode-generic statement's F case closes by contradiction. *)
Definition label_flow_mode_at_def:
  label_flow_mode_at ShapeO1 allow_own ctx =
    (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx) /\
  label_flow_mode_at ShapeO2 allow_own ctx =
    (allow_own /\ label_flow_own_ok_at ShapeO2 ctx)
End

Definition sym_steps_mode_at_def:
  sym_steps_mode_at ShapeO1 allow_own p env own n ss =
    sym_steps_mode allow_own p env own n ss /\
  sym_steps_mode_at ShapeO2 allow_own p env own n ss =
    (if allow_own then sym_steps_own_tbl p env own n ss
     else sym_steps p env n ss)
End

Definition sym_step_own_at_def:
  sym_step_own_at ShapeO1 p env own inst ss = sym_step_own p env own inst ss /\
  sym_step_own_at ShapeO2 p env own inst ss = sym_step_own_tbl p env own inst ss
End

Definition sym_steps_own_at_def:
  sym_steps_own_at ShapeO1 p env own n ss = sym_steps_own p env own n ss /\
  sym_steps_own_at ShapeO2 p env own n ss = sym_steps_own_tbl p env own n ss
End

Definition asm_static_wf_at_def:
  asm_static_wf_at ShapeO1 p = asm_static_wf p /\
  asm_static_wf_at ShapeO2 p = asm_static_wf_tbl p
End

(* O2: the data layout ownership facts, every data label is a label some
   DJMP lists, and the invoke targets.  O1's runtime_begin clause follows
   from unit_data_refs_ok's value-read clause. *)
Definition sym_unit_static_ok_at_def:
  sym_unit_static_ok_at ShapeO1 unit = sym_unit_static_ok unit /\
  sym_unit_static_ok_at ShapeO2 unit =
    (unit_data_refs_ok unit /\
     unit_data_labels_consistent unit /\
     (!l. MEM l (unit_data_label_refs unit) ==>
          ctx_djmp_listed unit.cu_context l) /\
     wf_invoke_targets unit.cu_context)
End

(* The CODECOPY bound for every pointer, at its own label's offset. *)
Definition focus_s7_symbolic_guard_own_at_def:
  focus_s7_symbolic_guard_own_at ShapeO1 lo cpl fn inst s =
    focus_s7_symbolic_guard_own lo cpl fn inst s /\
  focus_s7_symbolic_guard_own_at ShapeO2 lo cpl fn inst s =
    ((inst.inst_opcode <> INVOKE /\ ~is_terminator inst.inst_opcode ==>
      source_memory_reads_disjoint cpl inst s /\
      context_source_memory_writes_disjoint cpl inst s) /\
     (!dst x sz src l z off.
       inst.inst_opcode = CODECOPY /\ inst.inst_operands = [dst; Var x; sz] /\
       data_ptr_var fn l z x /\ eval_operand (Var x) s = SOME src /\
       FLOOKUP lo l = SOME off ==>
         w2n (src - n2w off) < dimword (:256) DIV 2))
End

(* Table bytes in the data environment encode lo's offsets. *)
Definition sym_table_lo_ok_def:
  sym_table_lo_ok lo p (env : string |-> byte list) <=>
    !h k l. MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
            h IN FDOM env ==>
      ?off. FLOOKUP lo l = SOME off /\ off < 2 ** (8 * symbol_size) /\
            TAKE symbol_size (DROP k (env ' h)) =
              pad_bytes symbol_size (encode_num_bytes off)
End

Definition asm_sym_rel_own_at_def:
  asm_sym_rel_own_at ShapeO1 lo p env own cs ss =
    asm_sym_rel_own lo p env own cs ss /\
  asm_sym_rel_own_at ShapeO2 lo p env own cs ss =
    (asm_sym_rel_own lo p env own cs ss /\ sym_table_lo_ok lo p env)
End

(* The device's code-label offsets.  O1: prog's own offsets.  O2: any
   offsets that are distinct between code labels; DJMP needs the final
   ones (lo_reloc_o2). *)
Definition code_labels_agree_at_def:
  code_labels_agree_at ShapeO1 prog lo = code_labels_agree prog lo /\
  code_labels_agree_at ShapeO2 prog lo =
    ((!l. MEM (AsmLabel l) prog ==> ?off. FLOOKUP lo l = SOME off /\
                                          off < dimword (:256)) /\
     (!l m. MEM (AsmLabel l) prog /\ MEM (AsmLabel m) prog /\
            lo ' l = lo ' m ==> l = m))
End

(* The device's jump map: each code label's offset under lo to its index;
   build_offset_to_pc's fold with lo's offsets in place of the running
   one. *)
Definition offset_to_pc_with_def:
  offset_to_pc_with lo prog =
    FOLDL (\m (i, inst).
             case inst of
               AsmLabel l =>
                 (case FLOOKUP lo l of SOME off => m |+ (off, i) | NONE => m)
             | _ => m)
          (FEMPTY : (num, num) fmap) (MAPi (\i inst. (i, inst)) prog)
End

Definition pc_map_at_def:
  pc_map_at ShapeO1 prog lo = build_offset_to_pc prog /\
  pc_map_at ShapeO2 prog lo = offset_to_pc_with lo prog
End

(* O2's label map for codegen output prog and finalized prog': every
   symbol of prog' takes its final offset, so a jump table's bytes name
   it; a code label the finalizer removed takes its prog offset plus
   65536, above every final offset (both programs are under 64 KiB). *)
Definition lo_reloc_o2_def:
  lo_reloc_o2 prog prog' =
    FUNION (SND (compute_label_offsets prog'))
      ((\off. off + 65536) o_f
         DRESTRICT (SND (compute_label_offsets prog))
                   {l | MEM (AsmLabel l) prog})
End

Definition lo_reloc_at_def:
  lo_reloc_at ShapeO1 prog prog' = lo_reloc prog prog' /\
  lo_reloc_at ShapeO2 prog prog' = lo_reloc_o2 prog prog'
End

Definition label_positions_ok_at_def:
  label_positions_ok_at ShapeO1 inst = label_positions_ok inst /\
  label_positions_ok_at ShapeO2 inst = o2_label_positions_ok inst
End

(* An ADD that moves a pointer: a label or a data pointer among its
   operands.  The numeric-ADD rows exclude it. *)
Definition ptr_add_def:
  ptr_add fn inst <=>
    inst.inst_opcode = ADD /\
    ?op. MEM op inst.inst_operands /\
         ((?l. op = Label l) \/ (?x l z. op = Var x /\ data_ptr_var fn l z x))
End

(* The per-pointer form of O1's inline code_end delta bound. *)
Definition ptr_delta_bound_ok_def:
  ptr_delta_bound_ok fn slo vs op <=>
    !x l z w off. op = Var x /\ data_ptr_var fn l z x /\
                  eval_operand op vs = SOME w /\ FLOOKUP slo l = SOME off ==>
                  w2n (w - n2w off) < dimword (:256) DIV 2
End

Definition code_end_bound_at_def:
  code_end_bound_at ShapeO1 fn lo vs src =
    (!x w off. src = Var x /\ code_end_var fn x /\
       eval_operand src vs = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2) /\
  code_end_bound_at ShapeO2 fn lo vs src = ptr_delta_bound_ok fn lo vs src
End

(* Every label a data section names is emitted as a code label.  Codegen
   emits the blocks its DFS reaches; a DJMP in an emitted block has its
   targets emitted, so this holds when every listing DJMP is reachable
   (target: codegen_assembly_data_refs_emitted, OPEN). *)
Definition data_refs_emitted_def:
  data_refs_emitted unit prog <=>
    !l. MEM l (unit_data_label_refs unit) ==> MEM (AsmLabel l) prog
End

(* Labels an instruction reads as a value have a data header in env. *)
Definition data_labels_env_ok_def:
  data_labels_env_ok ctx prog env <=>
    !fn inst l. MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) /\
                MEM (Label l) (inst_value_operands inst) ==>
      sym_data_label prog env l
End

Definition data_label_env_at_def:
  data_label_env_at ShapeO1 ctx inst p env =
    (sym_data_label p env "code_end" /\
     (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin")) /\
  data_label_env_at ShapeO2 ctx inst p env = data_labels_env_ok ctx p env
End

Theorem op_kind_ok_at_o1[simp]:
  op_kind_ok_at ShapeO1 = op_kind_ok
Proof
  simp[FUN_EQ_THM, op_kind_ok_at_def]
QED

Theorem sym_kinds_ok_at_o1[simp]:
  sym_kinds_ok_at ShapeO1 = sym_kinds_ok
Proof
  simp[FUN_EQ_THM, sym_kinds_ok_at_def, sym_kinds_ok_for_def, codegenSymRelTheory.sym_kinds_ok_def, op_kind_ok_at_def]
QED

Theorem label_flow_mode_at_o1[simp]:
  label_flow_mode_at ShapeO1 allow_own ctx =
    (if allow_own then label_flow_own_ok ctx else label_flow_ok ctx)
Proof
  simp[FUN_EQ_THM, label_flow_mode_at_def]
QED

Theorem sym_steps_mode_at_o1[simp]:
  sym_steps_mode_at ShapeO1 = sym_steps_mode
Proof
  simp[FUN_EQ_THM, sym_steps_mode_at_def]
QED

Theorem sym_step_own_at_o1[simp]:
  sym_step_own_at ShapeO1 = sym_step_own
Proof
  simp[FUN_EQ_THM, sym_step_own_at_def]
QED

Theorem sym_steps_own_at_o1[simp]:
  sym_steps_own_at ShapeO1 = sym_steps_own
Proof
  simp[FUN_EQ_THM, sym_steps_own_at_def]
QED

Theorem asm_static_wf_at_o1[simp]:
  asm_static_wf_at ShapeO1 = asm_static_wf
Proof
  simp[FUN_EQ_THM, asm_static_wf_at_def]
QED

Theorem sym_unit_static_ok_at_o1[simp]:
  sym_unit_static_ok_at ShapeO1 = sym_unit_static_ok
Proof
  simp[FUN_EQ_THM, sym_unit_static_ok_at_def]
QED

Theorem focus_s7_symbolic_guard_own_at_o1[simp]:
  focus_s7_symbolic_guard_own_at ShapeO1 = focus_s7_symbolic_guard_own
Proof
  simp[FUN_EQ_THM, focus_s7_symbolic_guard_own_at_def]
QED

Theorem asm_sym_rel_own_at_o1[simp]:
  asm_sym_rel_own_at ShapeO1 = asm_sym_rel_own
Proof
  simp[FUN_EQ_THM, asm_sym_rel_own_at_def]
QED

Theorem code_labels_agree_at_o1[simp]:
  code_labels_agree_at ShapeO1 = code_labels_agree
Proof
  simp[FUN_EQ_THM, code_labels_agree_at_def]
QED

Theorem pc_map_at_o1[simp]:
  pc_map_at ShapeO1 prog lo = build_offset_to_pc prog
Proof
  simp[FUN_EQ_THM, pc_map_at_def]
QED

Theorem lo_reloc_at_o1[simp]:
  lo_reloc_at ShapeO1 = lo_reloc
Proof
  simp[FUN_EQ_THM, lo_reloc_at_def]
QED

Theorem label_positions_ok_at_o1[simp]:
  label_positions_ok_at ShapeO1 = label_positions_ok
Proof
  simp[FUN_EQ_THM, label_positions_ok_at_def]
QED

Theorem code_end_bound_at_o1[simp]:
  code_end_bound_at ShapeO1 fn lo vs src =
    (!x w off. src = Var x /\ code_end_var fn x /\
       eval_operand src vs = SOME w /\ FLOOKUP lo "code_end" = SOME off ==>
       w2n (w - n2w off) < dimword (:256) DIV 2)
Proof
  simp[FUN_EQ_THM, code_end_bound_at_def]
QED

Theorem data_label_env_at_o1[simp]:
  data_label_env_at ShapeO1 ctx inst p env =
    (sym_data_label p env "code_end" /\
     (MEM (Label "runtime_begin") inst.inst_operands ==>
        sym_data_label p env "runtime_begin"))
Proof
  simp[FUN_EQ_THM, data_label_env_at_def]
QED
