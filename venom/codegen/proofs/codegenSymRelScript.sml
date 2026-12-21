(*
 * The symbolic twin of the codegen frame invariant: what codegen's assembly
 * holds, read in asmSymSem's symbolic semantics, where code and data
 * addresses are labels (Lab l d) rather than words.
 *
 * Every stack slot and spill slot of a frame holds a concrete word, except
 * the return-PC slots (Lab ret 0, ret the return label the caller pushed)
 * and the code_end-derived pointers (Lab "code_end" d).  Which operands are
 * which is fixed by the function: retpc_var for the first kind, and
 * code_end_var, the ADD [Label "code_end"; op] outputs and their ASSIGN
 * copies, for the second.
 *
 * TOP-LEVEL:
 *   code_end_var           - the code_end-derived variables of a function
 *   label_flow_ok          - no CODESIZE; code_end variables only copied or
 *                            CODECOPY's source, and CODECOPY reads only
 *                            runtime_begin or a code_end variable
 *   code_end_offset_ok     - a code_end CODECOPY's offset is below 2^255
 *   sym_unit_static_ok     - the data segment holds bytes only, has
 *                            runtime_begin when the code uses it, and every
 *                            INVOKE names a function of the context
 *   op_kind_ok             - the kind of symbolic value an operand's slot
 *                            holds in a frame
 *   sym_kinds_ok           - the kinds part of the frame invariant
 *   sym_frame_inv          - fn_frame_inv's symbolic twin
 *   asm_sym_steps_lockstep - an OK symbolic run is shadowed by a related
 *                            OK concrete run
 *)

Theory codegenSymRel
Ancestors
  asmSpliceOwn asmSymOwnCode
  asmDataEnv asmSymBridge asmSplice asmSymSem asmSem frameRel contextCodegenRel codegenRel
  asmSymTable symbolResolve codegenO2Vars o2UnitShapeDefs o2UnitShapeProps djmpStepFacts
  unitShapeDefs stackPlanTypes venomWf venomExecSemantics venomState
  venomInst allocaRemapSSA dfgAnalysisProps dfgDefs list finite_map arithmetic

Theorem active_inst_outcomes_replace[simp]:
  active_inst fn inst (s with vs_outcomes := os) = active_inst fn inst s
Proof
  simp[active_inst_def]
QED

(* ===== Label-flow facts of the Venom unit ===== *)

(* The variables holding a code_end-derived pointer: an ADD's output whose
   first operand is Label "code_end", and the ASSIGN copies of one.  Unlike
   retpc_var, there is no PHI case: label_flow_ok lets no PHI read one. *)
Inductive code_end_var:
[~seed:]
  (!fn inst op x.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ADD /\
    inst.inst_operands = [Label "code_end"; op] /\
    MEM x inst.inst_outputs ==> code_end_var fn x)
[~assign:]
  (!fn inst x y.
    MEM inst (fn_insts fn) /\ inst.inst_opcode = ASSIGN /\
    inst.inst_operands = [Var y] /\ MEM x inst.inst_outputs /\
    code_end_var fn y ==> code_end_var fn x)
End

(* P1 and P2 of the step-5 plan.  CODESIZE is a label misuse (the symbolic
   semantics has no code size); a code_end pointer is only copied or read
   by CODECOPY as its source; and CODECOPY's source is runtime_begin or such
   a pointer. *)
Definition label_flow_ok_def:
  label_flow_ok ctx <=>
    !fn inst.
      MEM fn ctx.ctx_functions /\ MEM inst (fn_insts fn) ==>
      inst.inst_opcode <> CODESIZE /\
      (!x. MEM (Var x) inst.inst_operands /\ code_end_var fn x ==>
           (inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var x]) \/
           (inst.inst_opcode = CODECOPY /\
            ?dst sz. inst.inst_operands = [dst; Var x; sz] /\
                     dst <> Var x /\ sz <> Var x)) /\
      (inst.inst_opcode = CODECOPY ==>
       ?dst src sz.
         inst.inst_operands = [dst; src; sz] /\
         (src = Label "runtime_begin" \/
          ?x. src = Var x /\ code_end_var fn x))
End

(* P3: bound a code_end-derived offset when CODECOPY reads it. Pure ADDs
   can be scheduled before a failing call or bounds check. *)
Definition code_end_offset_ok_def:
  code_end_offset_ok Inv ctx <=>
    !fn inst vs dst x sz w base.
      Inv ctx fn inst vs /\ inst.inst_opcode = CODECOPY /\
      inst.inst_operands = [dst; Var x; sz] /\ code_end_var fn x /\
      eval_operand (Var x) vs = SOME w /\
      FLOOKUP vs.vs_labels "code_end" = SOME base ==>
      w2n (w - base) < dimword (:256) DIV 2
End

(* The static clauses: the data segment holds bytes only (a DataLabel would
   be a code address in the data, AsmDataLabel, which asm_static_wf rules
   out); runtime_begin is a data header when the code reads it; and INVOKE
   jumps to a function's label. *)
Definition sym_unit_static_ok_def:
  sym_unit_static_ok unit <=>
    EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                      ds.ds_items) unit.cu_data_segment /\
    ((?fn inst. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label "runtime_begin") inst.inst_operands) ==>
     EXISTS (\ds. ds.ds_label = "runtime_begin") unit.cu_data_segment) /\
    wf_invoke_targets unit.cu_context
End

(* In SSA form, a code_end variable's one definition is its seed ADD or a
   copy of another code_end variable. *)
Theorem code_end_var_def_inst:
  !fn x inst.
    ssa_form fn /\ code_end_var fn x /\ MEM inst (fn_insts fn) /\
    MEM x inst.inst_outputs ==>
    (inst.inst_opcode = ADD /\ ?op. inst.inst_operands = [Label "code_end"; op]) \/
    (inst.inst_opcode = ASSIGN /\
     ?y. inst.inst_operands = [Var y] /\ code_end_var fn y)
Proof
  rpt strip_tac >>
  qpat_x_assum `code_end_var _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [code_end_var_cases]) >>
  rename1 `MEM def (fn_insts fn)` >>
  `def = inst` by metis_tac[allocaRemapSSATheory.ssa_unique_output] >>
  gvs[]
QED

(* retpc_shape_ok's clause on what defines a return-PC variable. *)
val retpc_def_tac =
  qpat_assum `!inst x. MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs /\
                       retpc_var fn x ==> _` (fn th => drule_all th);

(* No variable is both a return-PC variable and a code_end variable. *)
Theorem code_end_var_not_retpc_var:
  !fn x. code_end_var fn x ==> retpc_shape_ok fn ==> ~retpc_var fn x
Proof
  Induct_on `code_end_var` >> rpt strip_tac >>
  qpat_assum `retpc_shape_ok _`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  retpc_def_tac >> gvs[]
QED

Theorem data_ptr_var_def_inst:
  ssa_form fn /\ data_ptr_var fn l z x /\
  MEM inst (fn_insts fn) /\ MEM x inst.inst_outputs ==>
  (inst.inst_opcode = OFFSET /\ ?d. inst.inst_operands = [Lit d; Label l] /\ z = (d = 0w)) \/
  (inst.inst_opcode = ADD /\ ~z /\
   ((?op. (inst.inst_operands = [Label l; op] \/ inst.inst_operands = [op; Label l]) /\
          ~is_label_operand op) \/
    (?y op. (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
            data_ptr_var fn l T y))) \/
  (inst.inst_opcode = ASSIGN /\ ?y. inst.inst_operands = [Var y] /\ data_ptr_var fn l z y)
Proof
  rpt strip_tac >>
  qpat_x_assum `data_ptr_var _ _ _ _`
    (strip_assume_tac o ONCE_REWRITE_RULE [data_ptr_var_cases]) >>
  rename1 `MEM def (fn_insts fn)` >>
  `def = inst` by metis_tac[allocaRemapSSATheory.ssa_unique_output] >>
  gvs[] >> metis_tac[]
QED

Theorem data_ptr_var_not_retpc_var:
  !fn l z x. data_ptr_var fn l z x ==> retpc_shape_ok fn ==> ~retpc_var fn x
Proof
  Induct_on `data_ptr_var` >> rpt strip_tac >>
  qpat_assum `retpc_shape_ok _`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  retpc_def_tac >> gvs[]
QED

Definition data_ptr_at_def:
  data_ptr_at ShapeO1 fn x = code_end_var fn x /\
  data_ptr_at ShapeO2 fn x = (?l z. data_ptr_var fn l z x)
End

Theorem data_ptr_at_o1[simp]:
  data_ptr_at ShapeO1 = code_end_var
Proof
  simp[FUN_EQ_THM, data_ptr_at_def]
QED

Definition ptr_output_inst_at_def:
  ptr_output_inst_at ShapeO1 fn inst =
    (?op. inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op]) /\
  ptr_output_inst_at ShapeO2 fn inst =
    ((inst.inst_opcode = OFFSET /\ ?d l. inst.inst_operands = [Lit d; Label l]) \/
     (inst.inst_opcode = ADD /\
      ((?l op. (inst.inst_operands = [Label l; op] \/ inst.inst_operands = [op; Label l]) /\
               ~is_label_operand op) \/
       (?l y op. (inst.inst_operands = [Var y; op] \/ inst.inst_operands = [op; Var y]) /\
                 data_ptr_var fn l T y))))
End

Theorem ptr_output_inst_at_o1[simp]:
  ptr_output_inst_at ShapeO1 fn inst <=>
    ?op. inst.inst_opcode = ADD /\ inst.inst_operands = [Label "code_end"; op]
Proof
  simp[ptr_output_inst_at_def]
QED

Theorem not_ptr_output_inst_at_opcode:
  inst.inst_opcode <> ADD /\ inst.inst_opcode <> OFFSET ==>
  ~ptr_output_inst_at sh fn inst
Proof
  Cases_on `sh` >> simp[ptr_output_inst_at_def]
QED

Theorem ptr_output_inst_at_add_base:
  inst.inst_opcode = ADD /\ LENGTH inst.inst_operands = 2 /\
  MEM (Var y) inst.inst_operands /\ data_ptr_var fn l T y ==>
  ptr_output_inst_at ShapeO2 fn inst
Proof
  Cases_on `inst.inst_operands` >> simp[ptr_output_inst_at_def] >>
  rename1 `inst.inst_operands = h :: ops` >>
  Cases_on `ops` >> gvs[] >> strip_tac >>
  gvs[LENGTH_NIL] >> metis_tac[]
QED

(* ===== Symbolic kinds of operands ===== *)

(* The symbolic value sv may sit in the slot of operand op in fn's frame,
   ret being the return label the caller pushed: a word for a literal or an
   ordinary variable, Lab ret 0 for a return-PC variable, a code_end
   pointer for a code_end variable, and the label for a label.  Only the
   kind is fixed: which word, and which code_end delta, is the concrete
   state's business (asm_sym_rel).  Dead slots hold anything. *)
Definition op_kind_ok_def:
  op_kind_ok fn ret op sv <=>
    op = dead_stack_marker \/
    case op of
      Lit _ => (?w. sv = Val w)
    | Label l => sv = Lab l 0
    | Var x =>
        if retpc_var fn x then sv = Lab ret 0
        else if code_end_var fn x then
          (?d. d < dimword (:256) /\ sv = Lab "code_end" d)
        else (?w. sv = Val w)
End

Definition op_kind_ok_at_def:
  op_kind_ok_at ShapeO1 fn ret op sv = op_kind_ok fn ret op sv /\
  op_kind_ok_at ShapeO2 fn ret op sv =
    (op = dead_stack_marker \/
     case op of
       Lit _ => (?w. sv = Val w)
     | Label l => sv = Lab l 0
     | Var x =>
         if retpc_var fn x then sv = Lab ret 0
         else if data_ptr_at ShapeO2 fn x then
           (?l z d. data_ptr_var fn l z x /\ d < dimword (:256) /\
                    (z ==> d = 0) /\ sv = Lab l d)
         else (?w. sv = Val w))
End

Theorem op_kind_ok_at_o1[simp]:
  op_kind_ok_at ShapeO1 = op_kind_ok
Proof
  simp[FUN_EQ_THM, op_kind_ok_at_def]
QED

(* The ASSIGN-chain root of an operand has the operand's kind. *)
Theorem op_kind_ok_at_normalize_operand:
  !dfg visited op.
    dfg = dfg_build_function fn /\ ssa_form fn /\ fn_shape_ok_at sh fn ==>
    (op_kind_ok_at sh fn ret (normalize_operand dfg visited op) sv <=>
     op_kind_ok_at sh fn ret op sv)
Proof
  recInduct normalize_operand_ind >> rpt strip_tac >>
  simp[Once normalize_operand_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `FLOOKUP (dfg_build_function fn).dfg_defs v` >> simp[] >>
  rename1 `FLOOKUP _ v = SOME inst` >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  rename1 `inst.inst_operands = op1 :: ops` >>
  Cases_on `ops` >> simp[] >>
  `MEM v inst.inst_outputs /\ MEM inst (fn_insts fn)` by
    (irule dfg_build_function_correct >> simp[dfg_get_def_def]) >>
  first_x_assum (qspecl_then [`inst`, `op1`] mp_tac) >> simp[] >>
  disch_then kall_tac >>
  `retpc_shape_ok fn` by fs[o2UnitShapePropsTheory.fn_shape_ok_at_components] >>
  `~MEM inst.inst_opcode [DJMP; OFFSET; CODECOPY; ADD]` by simp[] >>
  `label_positions_ok inst` by
    metis_tac[djmpStepFactsTheory.fn_shape_ok_at_label_positions] >>
  qpat_x_assum `retpc_shape_ok _`
    (strip_assume_tac o REWRITE_RULE [retpc_shape_ok_def]) >>
  Cases_on `op1`
  >~ [`Label l`]
  >- gvs[label_positions_ok_def, is_label_operand_def]
  >~ [`Lit w`]
  >- (`~retpc_var fn v` by (strip_tac >> retpc_def_tac >> simp[]) >>
      `~code_end_var fn v` by
        (strip_tac >> drule_all code_end_var_def_inst >> simp[]) >>
      `!l z. ~data_ptr_var fn l z v` by
        (rpt strip_tac >> drule_all data_ptr_var_def_inst >> simp[]) >>
      Cases_on `sh` >>
      simp[op_kind_ok_at_def, op_kind_ok_def, data_ptr_at_def,
           stackPlanGenTheory.dead_stack_marker_def])
  >~ [`Var y`]
  >- (`retpc_var fn v <=> retpc_var fn y` by
        (eq_tac >> strip_tac
         >- (retpc_def_tac >> simp[])
         >> simp[retpc_var_def] >>
         irule (cj 2 copy_phi_var_rules) >> gvs[retpc_var_def] >>
         metis_tac[]) >>
      `code_end_var fn v <=> code_end_var fn y` by
        (eq_tac >> strip_tac
         >- (drule_all code_end_var_def_inst >> simp[])
         >> irule (cj 2 code_end_var_rules) >> metis_tac[]) >>
      `!l z. data_ptr_var fn l z v <=> data_ptr_var fn l z y` by
        (rpt gen_tac >> eq_tac >> strip_tac
         >- (drule_all data_ptr_var_def_inst >> simp[]) >>
         irule (List.nth (CONJUNCTS data_ptr_var_rules, 3)) >> metis_tac[]) >>
      Cases_on `sh` >>
      simp[op_kind_ok_at_def, op_kind_ok_def, data_ptr_at_def,
           stackPlanGenTheory.dead_stack_marker_def])
QED

(* The 32 memory bytes from off hold the symbolic value sv: a label's
   intact bytes, or no label bytes at all. *)
Definition mem_sval_at_def:
  mem_sval_at labs off (Lab l d) = (mem_label_at labs off = SOME (l, d)) /\
  mem_sval_at labs off (Val _) =
    (!i. in_mem_range off 32 i ==> i NOTIN FDOM labs)
End

(* ===== The frame invariant ===== *)

(* The kinds part of the frame invariant, which stack shuffles, spills and
   restores keep without looking at the concrete state: in fn's frame with
   planner state ps, ret the return label the caller pushed and srest the
   caller's symbolic stack below the frame, the frame stack holds values of
   its operands' kinds, each live spill slot holds a value of its operand's
   kind, and label bytes lie in spill regions only. *)
Definition sym_kinds_ok_def:
  sym_kinds_ok cp fn ret srest ps ss <=>
    (?top. ss.sym_stack = top ++ srest /\
           LIST_REL (op_kind_ok fn ret) (REVERSE ps.ps_stack) top) /\
    (!op off. FLOOKUP ps.ps_spilled op = SOME off ==>
       ?sv. op_kind_ok fn ret op sv /\ mem_sval_at ss.sym_mem_labels off sv) /\
    (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
End

Definition sym_kinds_ok_at_def:
  sym_kinds_ok_at sh cp fn ret srest ps ss <=>
    (?top. ss.sym_stack = top ++ srest /\
           LIST_REL (op_kind_ok_at sh fn ret) (REVERSE ps.ps_stack) top) /\
    (!op off. FLOOKUP ps.ps_spilled op = SOME off ==>
       ?sv. op_kind_ok_at sh fn ret op sv /\ mem_sval_at ss.sym_mem_labels off sv) /\
    (!b. b IN FDOM ss.sym_mem_labels ==> context_spill_byte cp b)
End

Theorem sym_kinds_ok_at_o1[simp]:
  sym_kinds_ok_at ShapeO1 = sym_kinds_ok
Proof
  simp[FUN_EQ_THM, sym_kinds_ok_at_def, sym_kinds_ok_def]
QED

Theorem sym_kinds_relevant_fields:
  !ps' ps cp fn ret srest ss.
  ps'.ps_stack = ps.ps_stack /\ ps'.ps_spilled = ps.ps_spilled /\
  sym_kinds_ok cp fn ret srest ps ss ==>
  sym_kinds_ok cp fn ret srest ps' ss
Proof
  simp[sym_kinds_ok_def]
QED

(* The symbolic state ss of program p against the concrete state cs: related
   (asm_sym_rel), of the right kinds, with the memory labels outside the
   frame's closure those at the frame's entry, labs0, and the return label
   a code label. *)
Definition sym_frame_inv_def:
  sym_frame_inv p env ctx cp fn ret srest labs0 ps cs ss <=>
    asm_sym_rel p env cs ss /\
    sym_kinds_ok cp fn ret srest ps ss /\
    (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
         FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
    (fn_has_retpc fn ==> MEM (AsmLabel ret) p)
End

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

Theorem asm_sym_rel_own_at_o1[simp]:
  asm_sym_rel_own_at ShapeO1 = asm_sym_rel_own
Proof
  simp[FUN_EQ_THM, asm_sym_rel_own_at_def]
QED

Theorem asm_sym_rel_own_at_preserved:
  asm_sym_rel_own_at sh lo p env own cs ss /\
  asm_sym_rel_own lo p env own cs' ss' ==>
  asm_sym_rel_own_at sh lo p env own cs' ss'
Proof
  Cases_on `sh` >> simp[asm_sym_rel_own_at_def]
QED

(* Symbolic execution at supplied label offsets and own-code bytes. *)
Definition sym_frame_inv_own_at_def:
  sym_frame_inv_own_at sh lo p env own ctx cp fn ret srest labs0 ps cs ss <=>
    asm_sym_rel_own_at sh lo p env own cs ss /\
    sym_kinds_ok_at sh cp fn ret srest ps ss /\
    (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
         FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
    (fn_has_retpc fn ==> MEM (AsmLabel ret) p)
End

Definition sym_frame_inv_own_o1_def:
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps cs ss <=>
    sym_frame_inv_own_at ShapeO1 lo p env own ctx cp fn ret srest labs0 ps cs ss
End

Theorem sym_frame_inv_own_def:
  !lo p env own ctx cp fn ret srest labs0 ps cs ss.
    sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps cs ss <=>
    asm_sym_rel_own lo p env own cs ss /\
    sym_kinds_ok cp fn ret srest ps ss /\
    (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
         FLOOKUP ss.sym_mem_labels b = FLOOKUP labs0 b) /\
    (fn_has_retpc fn ==> MEM (AsmLabel ret) p)
Proof
  simp[sym_frame_inv_own_o1_def, sym_frame_inv_own_at_def]
QED

(* ===== Runs ===== *)

(* The false mode recovers the original symbolic execution. *)
Definition sym_steps_mode_def:
  sym_steps_mode allow_own p env own n ss =
    if allow_own then sym_steps_own p env own n ss else sym_steps p env n ss
End



Theorem sym_steps_mode_add:
  !m n ss. sym_steps_mode allow_own p env own (m + n) ss =
           case sym_steps_mode allow_own p env own m ss of
             SymOK ss' => sym_steps_mode allow_own p env own n ss'
           | r => r
Proof
  Induct >> Cases_on `allow_own` >>
  fs[sym_steps_mode_def, sym_steps_def, sym_steps_own_def, ADD_CLAUSES] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  BasicProvers.CASE_TAC >> simp[]
QED

Theorem sym_steps_mode_compose:
  sym_steps_mode allow_own p env own m ss = SymOK mid /\
  sym_steps_mode allow_own p env own n mid = SymOK out ==>
  sym_steps_mode allow_own p env own (m + n) ss = SymOK out
Proof
  simp[sym_steps_mode_add]
QED

Theorem sym_steps_compose:
  sym_steps p env m ss = SymOK mid /\
  sym_steps p env n mid = SymOK out ==>
  sym_steps p env (m + n) ss = SymOK out
Proof
  simp[asmSpliceTheory.sym_steps_add]
QED

Theorem mem_sval_at_store_label:
  mem_sval_at (labs |++ GENLIST (\i. (off+i,(l,d,i))) 32) off (Lab l d)
Proof
  simp[mem_sval_at_def, mem_label_at_def, mstore_labels_lookup,
       EVERY_MEM, rich_listTheory.MEM_COUNT_LIST]
QED

Theorem store_label_lookup_outside:
  ~in_mem_range off 32 i ==>
  FLOOKUP (labs |++ GENLIST (\j. (off+j,(l,d,j))) 32) i = FLOOKUP labs i
Proof
  simp[mstore_labels_lookup, in_mem_range_def]
QED

Theorem mem_sval_at_clear:
  mem_sval_at (mem_labels_clear labs (in_mem_range off 32)) off (Val w)
Proof
  simp[mem_sval_at_def, mem_labels_clear_def,
       finite_mapTheory.FDOM_DRESTRICT, pred_setTheory.IN_APP]
QED

Theorem mem_sval_at_cong:
  !labs labs' off sv.
  (!i. in_mem_range off 32 i ==> FLOOKUP labs' i = FLOOKUP labs i) ==>
  (mem_sval_at labs' off sv <=> mem_sval_at labs off sv)
Proof
  rpt gen_tac >> strip_tac >>
  `!i. in_mem_range off 32 i ==> (i IN FDOM labs' <=> i IN FDOM labs)` by
    metis_tac[finite_mapTheory.FLOOKUP_DEF, optionTheory.NOT_SOME_NONE] >>
  `FLOOKUP labs' off = FLOOKUP labs off` by
    (first_x_assum irule >> simp[in_mem_range_def]) >>
  Cases_on `sv` >>
  simp[mem_sval_at_def, mem_label_at_def, listTheory.EVERY_MEM,
       rich_listTheory.MEM_COUNT_LIST] >>
  gvs[in_mem_range_def]
QED

Theorem sym_steps_mode_single:
  asm_block_at p ss.sym_base.as_pc [inst] ==>
  sym_steps_mode allow_own p env own 1 ss =
    if allow_own then sym_step_own p env own inst ss
    else sym_step p env inst ss
Proof
  Cases_on `allow_own` >> simp[sym_steps_mode_def] >> strip_tac >>
  `ss.sym_base.as_pc < LENGTH p /\ EL ss.sym_base.as_pc p = inst` by
    fs[asm_block_at_def] >>
  pure_once_rewrite_tac[numLib.num_CONV ``1:num``] >>
  pure_rewrite_tac[sym_steps_def, sym_steps_own_def] >> simp[] >>
  BasicProvers.CASE_TAC >> simp[sym_steps_def, sym_steps_own_def]
QED

Theorem sym_steps_single:
  asm_block_at p ss.sym_base.as_pc [inst] ==>
  sym_steps p env 1 ss = sym_step p env inst ss
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] sym_steps_mode_single) >>
  simp[sym_steps_mode_def]
QED

Theorem sym_step_dup_name:
  0 < n /\ n <= 16 ==>
  sym_step p env (AsmOp (dup_name n)) ss = sym_dup (n-1) ss
Proof
  strip_tac >>
  `n < SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0))))))))))))))))` by decide_tac >>
  pop_assum mp_tac >>
  pure_rewrite_tac[prim_recTheory.LESS_THM, prim_recTheory.NOT_LESS_0] >>
  strip_tac >> gvs[] >> simp[planExecTheory.dup_name_def] >>
  simp[sym_step_def, sym_step_op_def, dup_table_def]
QED

Theorem sym_step_swap_name:
  0 < n /\ n <= 16 ==>
  sym_step p env (AsmOp (swap_name n)) ss = sym_swap n ss
Proof
  strip_tac >>
  `n < SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC (SUC 0))))))))))))))))` by decide_tac >>
  pop_assum mp_tac >>
  pure_rewrite_tac[prim_recTheory.LESS_THM, prim_recTheory.NOT_LESS_0] >>
  strip_tac >> gvs[] >> simp[planExecTheory.swap_name_def] >>
  simp[sym_step_def, sym_step_op_def, dup_table_def, swap_table_def]
QED

Theorem sym_scratch_push:
  off < dimword (:256) ==>
  sym_step p env (AsmPush (encode_num_bytes off)) ss =
  SymOK (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
                   sym_stack := Val (n2w off) :: ss.sym_stack |>)
Proof
  strip_tac >>
  `word_of_bytes F (0w:bytes32) (REVERSE (encode_num_bytes off)) = n2w off` by
    (mp_tac (Q.SPEC `n2w off` (GEN_ALL strongPrefixSimTheory.push_encode_roundtrip)) >> simp[]) >>
  simp[sym_step_def, stackOpAsmSimTheory.asm_step_push_ok, sym_lift_def,
       asm_next_def, sym_state_component_equality]
QED

Theorem sym_step_push_bytes:
  !p env bytes ss.
    sym_step p env (AsmPush bytes) ss = SymOK
      (ss with <| sym_base := asm_next (ss.sym_base with as_stack := []);
         sym_stack := Val (word_of_bytes F (0w:bytes32) (REVERSE bytes)) ::
                      ss.sym_stack |> )
Proof
  simp[sym_step_def, asmSemTheory.asm_step_def, sym_lift_def,
       asmSemTheory.asm_next_def, asmSymSemTheory.FORALL_sym_state]
QED

(* The memory labels after a 32-byte store of sv at off. *)
Definition scratch_store_labels_def:
  scratch_store_labels labs off (Val w) =
    mem_labels_clear labs (in_mem_range off 32) /\
  scratch_store_labels labs off (Lab l d) =
    labs |++ GENLIST (\i. (off + i, (l,d,i))) 32
End

Theorem scratch_store_labels_outside:
  ~in_mem_range off 32 b ==>
  FLOOKUP (scratch_store_labels labs off sv) b = FLOOKUP labs b
Proof
  Cases_on `sv` >> pure_rewrite_tac[scratch_store_labels_def,
    mstore_labels_lookup] >>
  simp[mem_labels_clear_def, finite_mapTheory.FLOOKUP_DRESTRICT,
       in_mem_range_def]
QED

Theorem scratch_store_labels_at:
  mem_sval_at (scratch_store_labels labs off sv) off sv
Proof
  Cases_on `sv` >>
  rewrite_tac[scratch_store_labels_def, mem_sval_at_clear,
              mem_sval_at_store_label]
QED

Theorem scratch_store_labels_preserves_saved:
  old + 32 <= off \/ off + 32 <= old ==>
  (mem_sval_at (scratch_store_labels labs off sv) old saved <=>
   mem_sval_at labs old saved)
Proof
  strip_tac >> irule mem_sval_at_cong >>
  rpt strip_tac >> irule scratch_store_labels_outside >>
  gvs[in_mem_range_def]
QED

Theorem mem_sval_val_no_label:
  mem_sval_at labs off (Val w) ==>
  mem_label_at labs off = NONE /\ ~mem_labels_hit labs (in_mem_range off 32)
Proof
  simp[mem_sval_at_def, mem_labels_hit_def] >> strip_tac >>
  `FLOOKUP labs off = NONE` by
    (simp[finite_mapTheory.FLOOKUP_DEF] >>
     first_x_assum irule >> simp[in_mem_range_def]) >>
  simp[mem_label_at_def] >> metis_tac[]
QED

Theorem sym_mload_scratch_word:
  !ss off w stk.
  ss.sym_stack = Val off :: stk /\
  mem_sval_at ss.sym_mem_labels (w2n off) (Val w) ==>
  ?ss' w'. sym_mload ss = SymOK ss' /\
    ss'.sym_stack = Val w' :: stk /\
    ss'.sym_mem_labels = ss.sym_mem_labels /\
    ss'.sym_base.as_pc = ss.sym_base.as_pc + 1
Proof
  rpt strip_tac >> drule mem_sval_val_no_label >> strip_tac >>
  simp[sym_mload_def, sym_step_concrete_def, asm_op_arity_def,
       asm_op_arity_table_def, sval_val_def, asm_op_mem_reads_def,
       asm_op_mem_writes_def, sym_lift_def,
       asmSemTheory.asm_step_op_def, asmSemTheory.asm_step_arith_def,
       asmSemTheory.asm_step_compare_def, asmSemTheory.asm_step_bitwise_def,
       asmSemTheory.asm_step_memory_def, asmSemTheory.asm_mload_def,
       asmSemTheory.asm_next_def, mem_labels_clear_def,
       GSYM pred_setTheory.UNIV_DEF, finite_mapTheory.DRESTRICT_UNIV]
QED

Theorem sym_mstore_scratch_step:
  !ss off sv stk.
  ss.sym_stack = Val off :: sv :: stk ==>
  ?ss'. sym_mstore ss = SymOK ss' /\ ss'.sym_stack = stk /\
    ss'.sym_mem_labels = scratch_store_labels ss.sym_mem_labels (w2n off) sv /\
    ss'.sym_base.as_pc = ss.sym_base.as_pc + 1
Proof
  rpt gen_tac >> Cases_on `sv` >> strip_tac >>
  FIRST [simp[sym_mstore_def, sym_step_concrete_def, asm_op_arity_def,
       sval_val_def, asm_op_arity_table_def, asmSemTheory.log_table_def,
       asm_op_mem_reads_def, asm_op_mem_writes_def,
       mem_labels_hit_def, Excl "GENLIST_NUMERALS"]] >>
  FIRST [simp[sym_lift_def, asmSemTheory.asm_step_op_def, asmSemTheory.asm_step_arith_def,
       asmSemTheory.asm_step_compare_def, asmSemTheory.asm_step_bitwise_def,
       asmSemTheory.asm_step_memory_def,
       asmSemTheory.asm_mstore_def, asmSemTheory.asm_next_def,
       scratch_store_labels_def, Excl "GENLIST_NUMERALS"]]
QED

(* A run of n steps that ends ends the run with more fuel. *)
Theorem sym_steps_mode_terminal_run:
  !n ss fuel.
    sym_terminal (sym_steps_mode allow_own p env own n ss) ==>
    (if allow_own then sym_run_own p env own (n + fuel) ss
     else sym_run p env (n + fuel) ss) =
    sym_steps_mode allow_own p env own n ss
Proof
  Induct >> Cases_on `allow_own` >>
  fs[sym_steps_mode_def, sym_steps_def, sym_steps_own_def,
     sym_terminal_def, ADD_CLAUSES] >>
  rpt gen_tac >>
  simp[sym_run_SUC, Once sym_run_own_def] >>
  IF_CASES_TAC >> simp[sym_terminal_def] >>
  BasicProvers.CASE_TAC >> simp[sym_terminal_def] >>
  ONCE_REWRITE_TAC [ADD_COMM] >> simp[]
QED

Theorem sym_steps_terminal_run:
  !n ss fuel.
    sym_terminal (sym_steps p env n ss) ==>
    sym_run p env (n + fuel) ss = sym_steps p env n ss
Proof
  mp_tac (Q.INST [`allow_own` |-> `F`] sym_steps_mode_terminal_run) >>
  simp[sym_steps_mode_def]
QED

(* The execution induction is independent of the state relation. *)
Theorem asm_sym_steps_lockstep_from_run:
  (!ss. srun 0 ss = SymOK ss) /\
  (!n ss. srun (SUC n) ss =
    if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else case sstep (EL ss.sym_base.as_pc p) ss of
      SymOK out => srun n out
    | r => r) /\
  (!cs ss. R cs ss ==> ss.sym_base.as_pc = cs.as_pc) /\
  (!cs ss out.
     R cs ss /\ cs.as_pc < LENGTH p /\
     sstep (EL cs.as_pc p) ss = SymOK out ==>
     ?cs'. asm_step lo o2pc (EL cs.as_pc p) cs = AsmOK cs' /\ R cs' out) ==>
  !n cs ss ss'.
    R cs ss /\ srun n ss = SymOK ss' ==>
    ?cs'. asm_steps lo o2pc p n cs = AsmOK cs' /\ R cs' ss'
Proof
  strip_tac >> Induct >- simp[asm_steps_def] >>
  rpt gen_tac >> strip_tac >>
  `ss.sym_base.as_pc = cs.as_pc` by metis_tac[] >>
  Cases_on `cs.as_pc >= LENGTH p` >> gvs[] >>
  `cs.as_pc < LENGTH p` by simp[] >>
  Cases_on `sstep (EL cs.as_pc p) ss` >> gvs[] >>
  qpat_assum `!c s out. R c s /\ c.as_pc < LENGTH p /\ _ ==> _` drule_all >>
  strip_tac >>
  qpat_assum `!c s out. R c s /\ srun n s = SymOK out ==> _` drule_all >>
  simp[asm_steps_def]
QED

Theorem asm_sym_steps_mode_lockstep:
  (!cs ss. R cs ss ==> ss.sym_base.as_pc = cs.as_pc) /\
  (!cs ss out.
     R cs ss /\ cs.as_pc < LENGTH p /\
     (if allow_own then sym_step_own p env own (EL cs.as_pc p) ss
      else sym_step p env (EL cs.as_pc p) ss) = SymOK out ==>
     ?cs'. asm_step lo (build_offset_to_pc p) (EL cs.as_pc p) cs = AsmOK cs' /\
           R cs' out) ==>
  !n cs ss ss'.
    R cs ss /\ sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\ R cs' ss'
Proof
  strip_tac >>
  mp_tac (Q.INST [`o2pc` |-> `build_offset_to_pc p`,
    `srun` |-> `sym_steps_mode allow_own p env own`,
    `sstep` |-> `\inst ss. if allow_own then sym_step_own p env own inst ss
                          else sym_step p env inst ss`]
    asm_sym_steps_lockstep_from_run) >>
  impl_tac
  >- (Cases_on `allow_own` >> fs[sym_steps_mode_def, sym_steps_def, sym_steps_own_def] >>
      first_assum ACCEPT_TAC) >>
  simp[]
QED

(* A symbolic run that stays OK is shadowed by the concrete run, step for
   step (asm_sym_step): the concrete run is OK too, and the two end related. *)
Theorem asm_sym_steps_lockstep:
  !n cs ss ss'.
    asm_static_wf p /\ asm_sym_rel p env cs ss /\
    sym_steps p env n ss = SymOK ss' ==>
    ?cs'. asm_steps (SND (compute_label_offsets p)) (build_offset_to_pc p)
            p n cs = AsmOK cs' /\
          asm_sym_rel p env cs' ss'
Proof
  rpt strip_tac >>
  mp_tac (Q.INST [`allow_own` |-> `F`, `R` |-> `asm_sym_rel p env`,
                  `lo` |-> `SND (compute_label_offsets p)`]
    asm_sym_steps_mode_lockstep) >>
  simp[sym_steps_mode_def] >> impl_tac
  >- (conj_tac
      >- (rpt strip_tac >> fs[asm_sym_rel_def]) >>
      rpt strip_tac >> drule_all asm_sym_step >>
      simp[asm_sym_step_rel_def]) >>
  disch_then drule_all >> simp[]
QED

Theorem LIST_REL_select_indices:
  !R xs ys indices.
    LIST_REL R xs ys /\ EVERY (\i. i < LENGTH xs) indices ==>
    LIST_REL R (MAP (\i. EL i xs) indices) (MAP (\i. EL i ys) indices)
Proof
  simp[listTheory.LIST_REL_EL_EQN, listTheory.EVERY_EL,
       listTheory.EL_MAP]
QED

(* Region-local stores preserve the saved labels outside the frame closure. *)
Theorem sym_frame_region_labels_transfer:
  !ctx cp fn r labs labs0 labs'.
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  (!b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
       FLOOKUP labs b = FLOOKUP labs0 b) /\
  (!b. ~(r.sr_spill_base <= b /\ b < r.sr_spill_end) ==>
       FLOOKUP labs' b = FLOOKUP labs b) ==>
  !b. context_spill_byte cp b /\ ~closure_spill_byte ctx cp fn.fn_name b ==>
      FLOOKUP labs' b = FLOOKUP labs0 b
Proof
  rpt strip_tac >>
  `~(r.sr_spill_base <= b /\ b < r.sr_spill_end)` by
    (strip_tac >> fs[closure_spill_byte_def] >>
     metis_tac[fcgDefsTheory.fcg_path_def, relationTheory.RTC_REFL]) >>
  metis_tac[]
QED

Theorem sym_frame_inv_region_transfer:
  !p env ctx cp fn ret srest labs0 ps cs ss r cs' ss' ps'.
  sym_frame_inv p env ctx cp fn ret srest labs0 ps cs ss /\
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  asm_sym_rel p env cs' ss' /\
  sym_kinds_ok cp fn ret srest ps' ss' /\
  (!b. ~(r.sr_spill_base <= b /\ b < r.sr_spill_end) ==>
       FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) ==>
  sym_frame_inv p env ctx cp fn ret srest labs0 ps' cs' ss'
Proof
  simp[sym_frame_inv_def] >> rpt strip_tac >>
  metis_tac[sym_frame_region_labels_transfer]
QED

(* Successful old observations are unchanged by enabling own-code reads. *)
Theorem sym_codecopy_own_nonbad:
  (!msg. sym_codecopy p env ss <> SymBad msg) ==>
  sym_codecopy_own p env own ss = sym_codecopy p env ss
Proof
  Cases_on `ss.sym_stack` >> simp[sym_codecopy_def, sym_codecopy_own_def] >>
  rename1 `h::t` >> Cases_on `h` >>
  simp[sym_codecopy_def, sym_codecopy_own_def] >>
  Cases_on `t` >> simp[sym_codecopy_def, sym_codecopy_own_def] >>
  rename1 `h::t'` >> Cases_on `h` >>
  simp[sym_codecopy_def, sym_codecopy_own_def] >>
  Cases_on `t'` >> simp[sym_codecopy_def, sym_codecopy_own_def] >>
  rename1 `h::rest` >> Cases_on `h` >>
  simp[sym_codecopy_def, sym_codecopy_own_def]
QED

Theorem sym_step_own_nonbad:
  (!msg. sym_step p env inst ss <> SymBad msg) ==>
  sym_step_own p env own inst ss = sym_step p env inst ss
Proof
  Cases_on `inst` >> simp[sym_step_own_def, sym_step_def] >>
  rename1 `sym_step_op p env name ss` >>
  Cases_on `name = "CODESIZE"`
  >- simp[sym_step_op_def] >>
  Cases_on `name = "CODECOPY"`
  >- simp[sym_step_op_def, sym_step_op_own_def, sym_codecopy_own_nonbad] >>
  simp[sym_step_op_own_def]
QED

Theorem sym_steps_mode_nonbad:
  !n ss.
    (!msg. sym_steps p env n ss <> SymBad msg) ==>
    sym_steps_mode allow_own p env own n ss = sym_steps p env n ss
Proof
  Cases_on `allow_own` >> simp[sym_steps_mode_def] >>
  Induct >> simp[sym_steps_def, sym_steps_own_def] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  Cases_on `sym_step p env (EL ss.sym_base.as_pc p) ss` >> simp[] >>
  rpt strip_tac >>
  `sym_step_own p env own (EL ss.sym_base.as_pc p) ss =
   sym_step p env (EL ss.sym_base.as_pc p) ss` by
    (irule sym_step_own_nonbad >> simp[]) >>
  simp[]
QED

Theorem sym_steps_mode_ok:
  sym_steps p env n ss = SymOK ss' ==>
  sym_steps_mode allow_own p env own n ss = SymOK ss'
Proof
  strip_tac >>
  `sym_steps_mode allow_own p env own n ss = sym_steps p env n ss` by
    (irule sym_steps_mode_nonbad >> simp[]) >> simp[]
QED

(* The supplier obligation mentions only in-bounds, successful steps.  The
   relation in its conclusion keeps the same fixed own-code bytes. *)
Theorem asm_sym_steps_mode_lockstep_from_step:
  (!cs ss out.
     asm_sym_rel_own lo p env own cs ss /\ cs.as_pc < LENGTH p /\
     (if allow_own then
        sym_step_own p env own (EL cs.as_pc p) ss
      else sym_step p env (EL cs.as_pc p) ss) = SymOK out ==>
     ?cs'. asm_step lo (build_offset_to_pc p) (EL cs.as_pc p) cs = AsmOK cs' /\
           asm_sym_rel_own lo p env own cs' out) ==>
  !n cs ss ss'.
    asm_sym_rel_own lo p env own cs ss /\
    sym_steps_mode allow_own p env own n ss = SymOK ss' ==>
    ?cs'. asm_steps lo (build_offset_to_pc p) p n cs = AsmOK cs' /\
          asm_sym_rel_own lo p env own cs' ss'
Proof
  strip_tac >> ho_match_mp_tac asm_sym_steps_mode_lockstep >>
  conj_tac
  >- (rpt strip_tac >> fs[asm_sym_rel_own_def]) >>
  first_assum ACCEPT_TAC
QED

Theorem sym_frame_inv_own_region_transfer:
  !lo p env own ctx cp fn ret srest labs0 ps cs ss r cs' ss' ps'.
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps cs ss /\
  MEM r cp.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  asm_sym_rel_own lo p env own cs' ss' /\
  sym_kinds_ok cp fn ret srest ps' ss' /\
  (!b. ~(r.sr_spill_base <= b /\ b < r.sr_spill_end) ==>
       FLOOKUP ss'.sym_mem_labels b = FLOOKUP ss.sym_mem_labels b) ==>
  sym_frame_inv_own lo p env own ctx cp fn ret srest labs0 ps' cs' ss'
Proof
  simp[sym_frame_inv_own_def] >> rpt strip_tac >>
  metis_tac[sym_frame_region_labels_transfer]
QED
