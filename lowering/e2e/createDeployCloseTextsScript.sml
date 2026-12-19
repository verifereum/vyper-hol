Theory createDeployCloseTexts
Ancestors
  createExitCorrectness

(* The two deploy excuse closes with the source form widened from a runtime
   error to any error that is not revert data, the assert "UNREACHABLE"
   kept.  Old texts: byte copies of createExitCorrectnessScript.sml at
   fe4876e892; new texts: the same with that hypothesis only.  The stored
   check says which text the stored theorem is, before and after. *)

fun print_text label t =
  if type_of t <> bool then raise Fail ("not a proposition: " ^ label)
  else if not (null (free_vars t)) then raise Fail ("free variables in " ^ label)
  else print ("TEXT " ^ label ^ "\n" ^ term_to_string t ^ "\nEND TEXT\n");

fun close_tm t = list_mk_forall (free_vars t, t);

fun map_matching p f t =
  if p t then f t
  else if is_comb t then mk_comb (map_matching p f (rator t), map_matching p f (rand t))
  else if is_abs t then
    let val (v, b) = dest_abs t in mk_abs (v, map_matching p f b) end
  else t;

fun body t = snd (strip_forall t);

fun which label stored old new =
  if aconv (body stored) (body old) then print ("STORED " ^ label ^ " IS THE OLD TEXT\n")
  else if aconv (body stored) (body new) then print ("STORED " ^ label ^ " IS THE NEW TEXT\n")
  else raise Fail ("stored " ^ label ^ " is neither text");

fun as_derived label derived new =
  if aconv derived new
  then print (label ^ ": NEW TEXT IS THE DERIVED ONE\n")
  else raise Fail (label ^ ": new text differs from the derivation");

val narrow = ``(?m. exc = Error (RuntimeError m)) \/ exc = AssertException "UNREACHABLE"``;
val wide = ``(?e. exc = Error e /\ !d. e <> RevertData d) \/ exc = AssertException "UNREACHABLE"``;
fun widened old = map_matching (aconv narrow) (K wide) old;

(* lowering/e2e/createExitCorrectnessScript.sml:86-114 at fe4876e892. *)
val deploy_correct_excuse_close_old = ``
  ∀exc a rest rb entry rq SZ RD RQ b q final r0 es.
  (frame_resource_starved (shadow_head es) r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome (shadow_head es) r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises (shadow_head es) Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome (shadow_head es) r0 final (SOME exc) [] lgs) ∧
      call_requests (shadow_head es) ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests (shadow_head es)) ∧
  (2 * max_code_size < w2n SZ ∨
   LENGTH RQ = LENGTH (call_requests (shadow_head es))) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  ((∃m. exc = Error (RuntimeError m)) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'. run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
``;

val deploy_correct_excuse_close_new = ``
  ∀exc a rest rb entry rq SZ RD RQ b q final r0 es.
  (frame_resource_starved (shadow_head es) r0 final ∨
   (∃n out.
      (asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmRevert out ∧
       (∃lgs.
          frame_outcome (shadow_head es) r0 final (SOME Reverted) out.as_returndata lgs) ∧
       frame_inst_raises (shadow_head es) Reverted Revert ∨
       asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
       AsmFault out ∧
       ∃exc lgs.
         exc ≠ Reverted ∧ frame_outcome (shadow_head es) r0 final (SOME exc) [] lgs) ∧
      call_requests (shadow_head es) ≼ out.as_requests ∧ out.as_requests ≼ RQ) ∨
   ∃n c c'.
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q n b =
     AsmOK c ∧
     asm_steps (SND (compute_label_offsets q)) (build_offset_to_pc q) q
       (n + 1) b = AsmOK c' ∧ LENGTH c.as_requests = LENGTH RQ ∧
     c.as_gas_readings = RD ∧ (∃v off stk. c.as_stack = v::off::SZ::stk) ∧
     w2n SZ ≤ 2 * max_code_size ∧ c'.as_requests = RQ ⧺ [rq] ∧
     c'.as_requests ≼ call_requests (shadow_head es)) ∧
  (2 * max_code_size < w2n SZ ∨
   LENGTH RQ = LENGTH (call_requests (shadow_head es))) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  ((∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'. run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
``;

val () = as_derived "deploy_correct_excuse_close" (widened deploy_correct_excuse_close_old) deploy_correct_excuse_close_new;
val () = which "deploy_correct_excuse_close" (concl createExitCorrectnessTheory.deploy_correct_excuse_close) deploy_correct_excuse_close_old deploy_correct_excuse_close_new;
val () = print_text "deploy_correct_excuse_close, NEW" deploy_correct_excuse_close_new;

(* lowering/e2e/createExitCorrectnessScript.sml:127-156 at fe4876e892. *)
val deploy_excuse_close_unmet_count_old = ``
∀exc a rest rb entry final r0 h RQ es data env E prog' prog rp fin.
  fin ∈ accepted_finalizers ∧ fin rp prog = SOME prog' ∧ asm_static_wf prog ∧
  E.as_pc = 0 ∧ env = asm_data_env prog' E.as_code ∧
  asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code ∧
  asm_frame_prog_ok prog' ∧
  asm_frame_rel prog' data (shadow_head es) E (shadow_head es) ∧
  (∀SZ rq RD.
     asm_own_read_trace
       (λp r.
          ((∃out. r = SymRevert out ∧ out.sym_base.as_requests ≼ RQ) ∨
           (∃out. r = SymFault out ∧ out.sym_base.as_requests ≼ RQ) ∨
           ∃c c' v off stk.
             r = SymOK c ∧ c.sym_base.as_pc < LENGTH p ∧
             MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] ∧
             c.sym_stack = Val v::Val off::Val SZ::stk ∧
             LENGTH c.sym_base.as_requests = LENGTH RQ ∧
             c.sym_base.as_gas_readings = RD ∧
             sym_steps_own p env E.as_code 1 c = SymOK c' ∧
             c'.sym_base.as_requests = RQ ⧺ [rq]) ∨
          ∃a. r = SymOK a ∧ a.sym_base.as_pc < LENGTH p ∧
              (EL a.sym_base.as_pc p) = AsmOp "GAS" ∧
              a.sym_base.as_gas_readings = []) (λa. T) prog env E.as_code h
       (sym_init E)) ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧
  ((∃m. exc = Error (RuntimeError m)) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'.
    run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
``;

val deploy_excuse_close_unmet_count_new = ``
∀exc a rest rb entry final r0 h RQ es data env E prog' prog rp fin.
  fin ∈ accepted_finalizers ∧ fin rp prog = SOME prog' ∧ asm_static_wf prog ∧
  E.as_pc = 0 ∧ env = asm_data_env prog' E.as_code ∧
  asm_data_env_lo_ok (SND (compute_label_offsets prog')) prog' env E.as_code ∧
  asm_frame_prog_ok prog' ∧
  asm_frame_rel prog' data (shadow_head es) E (shadow_head es) ∧
  (∀SZ rq RD.
     asm_own_read_trace
       (λp r.
          ((∃out. r = SymRevert out ∧ out.sym_base.as_requests ≼ RQ) ∨
           (∃out. r = SymFault out ∧ out.sym_base.as_requests ≼ RQ) ∨
           ∃c c' v off stk.
             r = SymOK c ∧ c.sym_base.as_pc < LENGTH p ∧
             MEM (EL c.sym_base.as_pc p) [AsmOp "CREATE"; AsmOp "CREATE2"] ∧
             c.sym_stack = Val v::Val off::Val SZ::stk ∧
             LENGTH c.sym_base.as_requests = LENGTH RQ ∧
             c.sym_base.as_gas_readings = RD ∧
             sym_steps_own p env E.as_code 1 c = SymOK c' ∧
             c'.sym_base.as_requests = RQ ⧺ [rq]) ∨
          ∃a. r = SymOK a ∧ a.sym_base.as_pc < LENGTH p ∧
              (EL a.sym_base.as_pc p) = AsmOp "GAS" ∧
              a.sym_base.as_gas_readings = []) (λa. T) prog env E.as_code h
       (sym_init E)) ∧ run_call (shadow_head es) = SOME (r0,final) ∧
  wf_state es ∧ es.contexts = (entry,rb)::rest ∧
  entry.msgParams.outputTo = Code a ∧
  ((∃e. exc = Error e ∧ ∀d. e ≠ RevertData d) ∨ exc = AssertException "UNREACHABLE") ⇒
  ∃r es'.
    run_call es = SOME (r,es') ∧
    exception_outcome_rel exc es r es'
``;

val () = as_derived "deploy_excuse_close_unmet_count" (widened deploy_excuse_close_unmet_count_old) deploy_excuse_close_unmet_count_new;
val () = which "deploy_excuse_close_unmet_count" (concl createExitCorrectnessTheory.deploy_excuse_close_unmet_count) deploy_excuse_close_unmet_count_old deploy_excuse_close_unmet_count_new;
val () = print_text "deploy_excuse_close_unmet_count, NEW" deploy_excuse_close_unmet_count_new;
