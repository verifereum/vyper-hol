(*
 * Scratch statements: how the bound on label pointers read by CODECOPY,
 * code_end_offset_ok_at ShapeO2, gets from the lowered unit to the output.
 * Every Theorem here is a statement only, its proof is `cheat`.
 *
 * The bound is born at LowerDload and carried along the walk's stages.
 * Positions count from 0, as in EL k o2_fn_passes.  The walk is taken from a
 * non-static entry; a static entry gets the result from its shadow.
 *)
Theory o2CodeEndTransport
Ancestors
  contextRawReachable codegenO2Vars codegenSymO2Rel codegenSymOwnRel codegenSymRel
  staticShadowReachable staticShadowDefs dftGasOracleDefs dftRunRel gasCount
  o2RunAssignElim o2FnRowCheck o2PassContract o1PassContract o2PtrRow
  o2UnitShapeDefs unitTransformDefs unitMemInv memSafeRun ptrDiscipline
  lowerDloadDefs fcgDefs venomPassSchedule venomWf passSimulationDefs
  venomExecSemantics venomInst venomState list words finite_map

(* ===== The relation and the one walk lemma ===== *)

(* Every CODECOPY the target reaches with a pointer source comes from one the
   source reaches, with the same pointer value and the same label address. *)
Definition copy_pull_back_def:
  copy_pull_back C vs C' vs' <=>
    !fn' i' t dst' x' sz' l z'.
      raw_reachable vs' C' fn' i' t /\ i'.inst_opcode = CODECOPY /\
      i'.inst_operands = [dst'; Var x'; sz'] /\ data_ptr_var fn' l z' x' ==>
      ?fn i s dst x sz z.
        raw_reachable vs C fn i s /\ i.inst_opcode = CODECOPY /\
        i.inst_operands = [dst; Var x; sz] /\ data_ptr_var fn l z x /\
        eval_operand (Var x) s = eval_operand (Var x') t /\
        FLOOKUP s.vs_labels l = FLOOKUP t.vs_labels l
End

Theorem o2_code_end_walk:
  m <= n /\
  (!k. m <= k /\ k < n ==>
       copy_pull_back (stage k) (w k) (stage (SUC k)) (w (SUC k))) /\
  code_end_offset_ok_at ShapeO2 (raw_reachable (w m)) (stage m) ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable (w n)) (stage n)
Proof
  cheat
QED

(* ===== The static half: who may use a pointer ===== *)

(* Before LowerDload no variable holds a label pointer.  The two copy
   forwarding passes, 23 and 24, are held. *)
Theorem o2_no_label_pointer_step:
  k < 26 /\ k <> 23 /\ k <> 24 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
       (DROP (SUC k) o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp k) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp (SUC k)) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C /\
  (!fn l z x. MEM fn C.ctx_functions ==> ~data_ptr_var fn l z x) ==>
  label_flow_own_ok_at ShapeO2 C' /\
  (!fn l z x. MEM fn C'.ctx_functions ==> ~data_ptr_var fn l z x)
Proof
  cheat
QED

(* From LowerDload's output to the end of the walk, but for MakeSSA at 38.
   The output's label_flow_own_ok_at is also a premise of code generation at
   ShapeO2. *)
Theorem o2_label_flow_step:
  26 < k /\ k < LENGTH o2_fn_passes /\ k <> 38 /\
  ctx_pass_stage rpolicy (EL k o2_fn_passes)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
       (DROP (SUC k) o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp k) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp (SUC k)) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C ==>
  label_flow_own_ok_at ShapeO2 C'
Proof
  cheat
QED

(* A variable that holds a label pointer has one defining instruction. *)
fun pointer_single_def X = ``
  !fn l z x i j.
    MEM fn (^X).ctx_functions /\ data_ptr_var fn l z x /\
    MEM i (fn_insts fn) /\ MEM j (fn_insts fn) /\
    MEM x i.inst_outputs /\ MEM x j.inst_outputs ==> i = j``;

(* MakeSSA at 38 inserts a PHI only for a variable with several definitions,
   and no PHI may read a label pointer.  Its input is not in SSA form, so the
   single definition is a premise here; o2_fmp_lowering_pointer_single_def
   supplies it. *)
Theorem o2_label_flow_make_ssa_step:
  ctx_pass_stage rpolicy (CFP_Simple VP_MakeSSA)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 39 (DROP 39 o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 38) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 39) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C /\
  ^(pointer_single_def ``C:venom_context``) ==>
  label_flow_own_ok_at ShapeO2 C'
Proof
  cheat
QED

(* FmpLowering's input is in SSA form (o2_fn_row at 37), and the only variable
   it defines more than once holds the free-memory pointer. *)
Theorem o2_fmp_lowering_pointer_single_def:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 38 (DROP 38 o2_fn_passes)) C C' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 37) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 38) C'.ctx_functions /\
  label_flow_own_ok_at ShapeO2 C ==>
  ^(pointer_single_def ``C':venom_context``)
Proof
  cheat
QED

(* ===== The birth, at LowerDload ===== *)

(* lower_dload_stage_code_end_static at ShapeO2, for a pointer to any label,
   with the static half in the conclusion. *)
Theorem o2_lower_dload_code_end:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view C C' /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of F o2_ptr_ok D C vs /\ callee_first names C.ctx_functions /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = v.vs_code /\ s.vs_data_section = v.vs_data_section) C vs /\
  LENGTH v.vs_data_section < dimword (:256) DIV 2 /\
  label_flow_own_ok_at ShapeO2 C /\
  (!fn l z x. MEM fn C.ctx_functions ==> ~data_ptr_var fn l z x) ==>
  label_flow_own_ok_at ShapeO2 C' /\
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C'
Proof
  cheat
QED

(* ===== The steps ===== *)

(* AssignElimination, at 31, 34, 51 and 53, by one text.  It asks for no
   source or static invariant: both need fn_fmp_signature = NONE, which
   FmpLowering ends at 37. *)
Theorem ae_copy_pull_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY wf_ssa C.ctx_functions /\
  o1_run_state_ok vs /\ label_flow_own_ok_at ShapeO2 C ==>
  copy_pull_back C vs C' vs
Proof
  cheat
QED

(* FmpLowering, at 37.  It changes the frame pointer of the entry state;
   RemoveUnused changes the entry too, where it deletes a GAS instruction and
   the reading list is padded.  The walk lemma lets the entry vary.  The
   premises are those of fmp_lowering_code_end_relocate_static, at ShapeO2 and
   at a non-static entry. *)
Theorem fmp_lowering_copy_pull_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_FmpLowering)
    (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy 38 (DROP 38 o2_fn_passes)) C C' /\
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_no_djmp 37) C.ctx_functions /\
  callee_first names C.ctx_functions /\
  o1_run_state_ok w /\ v = w with <| vs_fmp := fmp; vs_initial_fmp := fmp |> /\
  o1_static_inv D C v /\
  (!g i bound.
     MEM g C'.ctx_functions /\ MEM i (fn_insts g) /\
     i.inst_opcode = INITIAL_FMP /\ i.inst_operands = [Lit bound] ==>
     initial_fmp_value (w2n w.vs_initial_fmp) (w2n bound) <= w2n fmp) /\
  fmp_variant_room (SOME fmp) C' w /\
  label_flow_own_ok_at ShapeO2 C ==>
  copy_pull_back C v C' w
Proof
  cheat
QED

(* DFT and the last CFGNormalization, at 58 and 59: o1_code_end_dft_exit_fixed
   at ShapeO2.  From a non-static entry no reached state is in a static abort
   prefix, so the bound comes whole and without the second arm. *)
Theorem o2_code_end_dft_exit:
  ctx_pass_stage rpolicy (CFP_Simple VP_DFT) view C C' /\
  ctx_pass_stage rpolicy (CFP_Simple VP_CFGNormalization) view' C' C'' /\
  o1_ctx_shape_at ShapeO2 C /\ o1_ctx_shape_at ShapeO2 C' /\
  EVERY (o2_fn_row_no_djmp 58) C.ctx_functions /\
  EVERY (o2_fn_row_no_djmp 59) C'.ctx_functions /\
  ctx_labels_bound C vs.vs_labels /\ o1_run_state_ok vs /\
  (!fuel. gas_res_rel (run_context fuel C (vs with vs_gas_readings := rds))
            (ev_context orc fuel C vs)) /\
  (!p d fn inst t. ev_reachable orc vs C p d fn inst t ==>
     ?ws. raw_reachable (vs with vs_gas_readings := rds) C fn inst
            (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable vs C' fn inst t ==>
     ?p d. ev_reachable orc vs C' p d fn inst
             (t with vs_gas_readings := vs.vs_gas_readings)) /\
  label_flow_own_ok_at ShapeO2 C /\
  code_end_offset_ok_at ShapeO2
    (raw_reachable (vs with vs_gas_readings := rds)) C ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C''
Proof
  cheat
QED

(* ===== From the shadow to a static entry ===== *)

(* Over the landed static_shadow_raw_reachable. *)
Theorem static_shadow_code_end_offset_ok:
  vs.vs_call_ctx.cc_static /\
  code_end_offset_ok_at ShapeO2 (raw_reachable (static_shadow vs)) C ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable vs) C
Proof
  cheat
QED

(* ===== The whole walk at a static entry ===== *)

(* The bound at the output for a static entry vs_out and pointers to any
   label.  The stages' entries w are given, so the theorem that builds the
   walk uses its own.  The walk is taken at the shadow from 26, where
   LowerDload gives birth to the bound, to DFT's input at 58, whose readings
   rds and oracle orc are those of o2_dft_stage_static_shadow. *)
Theorem o2_code_end_offset_ok_static_walk:
  vs_out.vs_call_ctx.cc_static /\
  (!k. 26 <= k /\ k < LENGTH o2_fn_passes ==>
       ctx_pass_stage rpolicy (EL k o2_fn_passes)
         (walk_view_at ShapeO2 o2_fn_row_no_djmp rpolicy (SUC k)
            (DROP (SUC k) o2_fn_passes)) (stage k) (stage (SUC k))) /\
  (!k. 26 <= k /\ k <= LENGTH o2_fn_passes ==>
       o1_ctx_shape_at ShapeO2 (stage k) /\
       EVERY (o2_fn_row_no_djmp k) (stage k).ctx_functions) /\
  w 27 = w 26 /\ w 58 = static_shadow vs_out with vs_gas_readings := rds /\
  (!k. 26 < k /\ k < 58 ==>
       copy_pull_back (stage k) (w k) (stage (SUC k)) (w (SUC k))) /\
  dead_wf D /\ o1_run_state_ok (w 26) /\ src_inv_of F o2_ptr_ok D (stage 26) (w 26) /\
  callee_first names (stage 26).ctx_functions /\
  mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
    s.vs_code = (w 26).vs_code /\
    s.vs_data_section = (w 26).vs_data_section) (stage 26) (w 26) /\
  LENGTH (w 26).vs_data_section < dimword (:256) DIV 2 /\
  label_flow_own_ok_at ShapeO2 (stage 26) /\
  (!fn l z x. MEM fn (stage 26).ctx_functions ==> ~data_ptr_var fn l z x) /\
  ctx_labels_bound (stage 58) vs_out.vs_labels /\
  o1_run_state_ok (static_shadow vs_out) /\
  (!fuel. gas_res_rel
     (run_context fuel (stage 58) (static_shadow vs_out with vs_gas_readings := rds))
     (ev_context orc fuel (stage 58) (static_shadow vs_out))) /\
  (!p d fn inst t. ev_reachable orc (static_shadow vs_out) (stage 58) p d fn inst t ==>
     ?ws. raw_reachable (static_shadow vs_out with vs_gas_readings := rds)
            (stage 58) fn inst (t with vs_gas_readings := ws)) /\
  (!fn inst t. raw_reachable (static_shadow vs_out) (stage 59) fn inst t ==>
     ?p d. ev_reachable orc (static_shadow vs_out) (stage 59) p d fn inst
             (t with vs_gas_readings := (static_shadow vs_out).vs_gas_readings)) ==>
  code_end_offset_ok_at ShapeO2 (raw_reachable vs_out) (stage (LENGTH o2_fn_passes))
Proof
  cheat
QED
