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

(* From LowerDload's output to the end of the walk.  The output's
   label_flow_own_ok_at is also a premise of code generation at ShapeO2. *)
Theorem o2_label_flow_step:
  26 < k /\ k < LENGTH o2_fn_passes /\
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

(* AssignElimination, at 31 34 51 53: the pattern of a pass whose run stage
   already pairs the reached states. *)
Theorem ae_copy_pull_back:
  ctx_pass_stage rpolicy (CFP_Simple VP_AssignElimination) view C C' /\
  o2_src_pre D lo C vs /\ label_flow_own_ok_at ShapeO2 C ==>
  copy_pull_back C vs C' vs
Proof
  cheat
QED

(* FmpLowering, at 37, the one step that changes the entry state.  The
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
