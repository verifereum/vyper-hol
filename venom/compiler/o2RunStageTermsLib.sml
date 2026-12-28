structure o2RunStageTermsLib =
struct
open HolKernel Parse boolLib bossLib
open venomInstTheory venomStateTheory venomExecSemanticsTheory
open o1PassContractTheory o2PassContractTheory o2UnitShapeDefsTheory o2FnRowCheckTheory
open o2PtrRowTheory ptrDisciplineTheory venomPassScheduleTheory venomPassDispatcherTheory
open o1PassLiftTheory o2RunGasPrefixLib

(* ===== Clause templates ===== *)

(* A revert of the run in X is a revert in Y, at the same state and fuel,
   with the same payload. *)
fun revert_in X Y = ``
  !fuel u. run_context fuel ^X vs = Abort Revert_abort u ==>
    ?u'. run_context fuel ^Y vs = Abort Revert_abort u' /\
         u'.vs_returndata = u.vs_returndata``;


(* Each step of pass from C to C' runs from a supply whose used ids are
   below its counter. *)
fun ok_supply_steps pass X Y = ``
  LIST_REL (\fn fn'. ?observed s out.
      fn_pass_step rpolicy ^pass observed s fn out /\ ir_supply_inst_ok s /\
      out.fpo_function = fn')
    ^X.ctx_functions ^Y.ctx_functions``;

(* The run stage of pass at the input rows js, under its own antecedents
   hyps, giving the invariant out at its output; mode is the
   callee-entry-taint boolean of the input's source invariant. *)
fun stage_in mode run_state out pass js hyps = ``
  MEM j ^js /\
  ctx_pass_stage rpolicy ^pass view C C' /\
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv j) C.ctx_functions /\
  dead_wf D /\ ^run_state /\ src_inv_of ^mode o2_ptr_ok D C vs /\
  ^hyps ==>
  ctx_sim_fuel I D C C' vs vs /\
  ^out /\
  ^(revert_in ``C:venom_context`` ``C':venom_context``) /\
  ^(prefix_in ``C:venom_context`` ``C':venom_context``)
  (* slot 2: the stale-pointer fact, deleted if it is carried as a code
     fact *)``;

val run_ok = ``o1_run_state_ok vs``;

fun carried mode run_state =
  stage_in mode run_state ``src_inv_of ^mode o2_ptr_ok D C' vs``;

val stage = carried ``F`` run_ok;

val ao_run_stage_term =
  stage ``CFP_Simple VP_AlgebraicOptimization`` ``[4; 15]``
     (ok_supply_steps ``CFP_Simple VP_AlgebraicOptimization``
        ``C:venom_context`` ``C':venom_context``);

fun scfg_no_djmp j C = ``
  MEM ^j [0; 6; 12] ==>
  !fn bb. MEM fn ^C.ctx_functions /\ MEM bb fn.fn_blocks /\
          bb.bb_instructions <> [] ==>
          (LAST bb.bb_instructions).inst_opcode <> DJMP``;

val scfg_run_stage_term =
  stage ``CFP_Simple VP_SimplifyCFG`` ``[0; 6; 12; 22]``
     (scfg_no_djmp ``j:num`` ``C:venom_context``);

fun res_rel r r' = ``
  case (^r, ^r') of
    (IntRet v x1, IntRet v' x2) => v' = v /\ Q x1 x2
  | (Halt x1, Halt x2) => Q x1 x2
  | (Abort a x1, Abort a' x2) => a' = a /\ Q x1 x2
  | _ => F``;

(* The lift's antecedents, with fn_rel the per-function relation at an
   entry s and source fuel, both functions run in the transformed C'.
   - the per-function relation: the pass's function-level theorem, at the
     entries E admits;
   - the callee-entry fact: E admits the entry state run_context hands
     the entry function and every setup state an INVOKE of the source run
     hands its callee; supplier per pass;
   - Q's congruence: the functions of C and C' run from Q-related states
     with the same variables and position give Q-related results;
   - Q ignores the four fields execution_frame blanks, is kept by
     setup_callee and by the return (merge_callee_state, adopt_return_fmp,
     bind_outputs), is transitive, and gives dead_result_rel at Halt. *)
fun nb tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm));

fun lift_cover e = ``
  (!name fn lbl.
     C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
     fn_entry_label fn = SOME lbl ==>
     ^e fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                      vs_inst_idx := 0|>)) /\
  (!stk PG G tn caller inv s nm ops callee args cs.
     frame_reachable_while retaint (\G tn fn inst u. T) vs C stk PG G tn caller inv s /\
     active_inst caller inv s /\ inv.inst_opcode = INVOKE /\
     decode_invoke inv = SOME (nm, ops) /\
     lookup_function nm C.ctx_functions = SOME callee /\
     eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
     ^e callee cs)``;

fun lift_hyps fn_rel = ``
  LIST_REL (\fn fn'.
      fn'.fn_name = fn.fn_name /\ fn_entry_label fn' = fn_entry_label fn /\
      !s fuel. E fn s /\ fn_entry_state fn s /\
               terminates (run_blocks fuel C' fn s) ==> ^fn_rel)
    C.ctx_functions C'.ctx_functions /\
  ^(lift_cover ``E:ir_function -> venom_state -> bool``) /\
  (!fn t t' fuel.
     (MEM fn C.ctx_functions \/ MEM fn C'.ctx_functions) /\ Q t t' /\
     t'.vs_vars = t.vs_vars /\ t'.vs_current_bb = t.vs_current_bb /\
     t'.vs_inst_idx = t.vs_inst_idx /\ t'.vs_prev_bb = t.vs_prev_bb /\
     terminates (frame_run fuel C' fn t) ==>
     ^(res_rel ``frame_run fuel C' fn t`` ``frame_run fuel C' fn t'``)) /\
  (!s s' x b i p. Q s s' ==>
     Q (s with <|vs_vars := x; vs_current_bb := b; vs_inst_idx := i;
                 vs_prev_bb := p|>)
       (s' with <|vs_vars := x; vs_current_bb := b; vs_inst_idx := i;
                  vs_prev_bb := p|>)) /\
  (!fn args t t' u u'.
     Q t t' /\ setup_callee fn args t = SOME u /\
     setup_callee fn args t' = SOME u' ==>
     Q u u') /\
  (!outs ret t t' e e' r r'.
     Q t t' /\ t'.vs_vars = t.vs_vars /\ t'.vs_current_bb = t.vs_current_bb /\
     t'.vs_inst_idx = t.vs_inst_idx /\ t'.vs_prev_bb = t.vs_prev_bb /\
     Q e e' /\
     bind_outputs outs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state t e)) = SOME r /\
     bind_outputs outs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state t' e')) = SOME r' ==>
     Q r r') /\
  (!s. Q s s) /\
  (!s1 s2 s3. Q s1 s2 /\ Q s2 s3 ==> Q s1 s3) /\
  (!s s'. Q s s' ==> dead_result_rel D (Halt s) (Halt s')) /\
  C'.ctx_entry = C.ctx_entry /\
  (!fuel v t. run_context fuel C vs <> IntRet v t) /\
  vs.vs_vars = FEMPTY /\ ~vs.vs_halted /\
  terminates (run_context fuel C vs)``;

end
