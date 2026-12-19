Theory createGasLinkCaseTexts
Ancestors
  e2eRequestCutDefs e2eCorrectness

(* The call side's whole-run block in call_pipeline_gas_link, its copy in
   vyper_call_correct_from_gas_link's hypothesis and the consumer
   vyper_call_correct_at_marks_own's hypothesis, each with the alternative
   that h1 gives the signed gas link definition's whole-run clause: the
   block as it is, or every terminating source run halting exceptionally
   with the frame failing.  Old texts: byte copies of
   e2eCorrectnessScript.sml at fe4876e892; new texts: the same with that
   alternative only.  The stored check says which text the stored theorem
   is, before and after. *)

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

fun is_block t = is_forall t andalso fst (dest_var (fst (dest_forall t))) = "H";
fun with_alternative frame old =
  case find_terms is_block old of
      [blk] =>
        let
          val (h, b) = dest_forall blk
          val (ant, c) = dest_imp b
          val cs = strip_conj c
          val () = if length cs = 4 then () else raise Fail "block not as read"
          val halt = snd (dest_conj (snd (dest_disj (last cs))))
          val () = if is_forall halt then () else raise Fail "halt line not as read"
          val blk' = mk_forall (h, mk_imp (ant, mk_disj (c, mk_conj (halt, frame))))
        in map_matching (aconv blk) (K blk') old end
    | bs => raise Fail (Int.toString (length bs) ^ " blocks");

(* lowering/e2eCorrectnessScript.sml:1546-1611 at fe4876e892. *)
val call_pipeline_gas_link_old = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp r es'.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    (?shadow_ctx. !vs.
       raw_variant fmp vs vs0 ==>
       ?marks.
         source_unit_execution_correct_with shadow_ctx marks
           tops ret am txp unit vs) /\
    run_call es = SOME (r, es') /\
    ~frame_resource_starved es r es' ==>
    gas_readings_rel (gas_readings es)
      (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
         ?vs marks tail.
           gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
           raw_variant fmp vs vs0 /\
           (!H:(bool # bytes32 # type_value) list # num list.
              (?fr. terminates (run_context fr unit.cu_context vs)) /\
              raw_unit_memory_ok unit.cu_context vs /\
              ptr_discipline 0 unit.cu_context vs /\
              taint_within
                (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                unit.cu_context vs /\
              mem_inv dload_offset_ok unit.cu_context vs /\
              mem_inv dload_headroom_ok unit.cu_context vs /\
              mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
                unit.cu_context vs ==>
              ctx_sim
                (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                unit.cu_context out.po_unit.cu_context vs
                vs0 /\
              (!fuel fuel' post tpost.
                 run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                 run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
                 tpost.vs_returndata = post.vs_returndata) /\
              (fin = asm_opt_finalizer ==>
                 code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                                     ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
              ((o1_lowered_inv out.po_unit.cu_context vs0 /\
                (fin = asm_opt_finalizer ==>
                   code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
               ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                            lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                    out.po_unit.cu_context vs0) /\
                !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                       ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) /\
           source_unit_execution_correct_at marks tops ret am txp unit vs)
``;

val call_pipeline_gas_link_new = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp r es'.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    (?shadow_ctx. !vs.
       raw_variant fmp vs vs0 ==>
       ?marks.
         source_unit_execution_correct_with shadow_ctx marks
           tops ret am txp unit vs) /\
    run_call es = SOME (r, es') /\
    ~frame_resource_starved es r es' ==>
    gas_readings_rel (gas_readings es)
      (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
         ?vs marks tail.
           gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
           raw_variant fmp vs vs0 /\
           (!H:(bool # bytes32 # type_value) list # num list.
              (?fr. terminates (run_context fr unit.cu_context vs)) /\
              raw_unit_memory_ok unit.cu_context vs /\
              ptr_discipline 0 unit.cu_context vs /\
              taint_within
                (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                unit.cu_context vs /\
              mem_inv dload_offset_ok unit.cu_context vs /\
              mem_inv dload_headroom_ok unit.cu_context vs /\
              mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
                unit.cu_context vs ==>
              (ctx_sim
                (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                unit.cu_context out.po_unit.cu_context vs
                vs0 /\
              (!fuel fuel' post tpost.
                 run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                 run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
                 tpost.vs_returndata = post.vs_returndata) /\
              (fin = asm_opt_finalizer ==>
                 code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                                     ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
              ((o1_lowered_inv out.po_unit.cu_context vs0 /\
                (fin = asm_opt_finalizer ==>
                   code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
               ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                  mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                            lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                    out.po_unit.cu_context vs0) /\
                !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                       ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) \/
             ((!fuel. terminates (run_context fuel unit.cu_context vs) ==>
                 ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) /\
               ?exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs)) /\
           source_unit_execution_correct_at marks tops ret am txp unit vs)
``;

val () = as_derived "call_pipeline_gas_link"
  (with_alternative ``?exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs`` call_pipeline_gas_link_old) call_pipeline_gas_link_new;
val () = which "call_pipeline_gas_link" (concl e2eCorrectnessTheory.call_pipeline_gas_link) call_pipeline_gas_link_old call_pipeline_gas_link_new;
val () = print_text "call_pipeline_gas_link, NEW" (close_tm call_pipeline_gas_link_new);

(* lowering/e2eCorrectnessScript.sml:1732-1796 at fe4876e892. *)
val vyper_call_correct_from_gas_link_old = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp r es'.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    external_return_type tops tx.function_name = ret /\
    run_call es = SOME (r, es') /\
    (frame_resource_starved es r es' \/
     gas_readings_rel (gas_readings es)
       (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
          ?vs marks tail.
            gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
            raw_variant fmp vs vs0 /\
            (!H:(bool # bytes32 # type_value) list # num list.
               (?fr. terminates (run_context fr unit.cu_context vs)) /\
               raw_unit_memory_ok unit.cu_context vs /\
               ptr_discipline 0 unit.cu_context vs /\
               taint_within
                 (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                 unit.cu_context vs /\
               mem_inv dload_offset_ok unit.cu_context vs /\
               mem_inv dload_headroom_ok unit.cu_context vs /\
               mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                 s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
                 unit.cu_context vs ==>
               ctx_sim
                 (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                 unit.cu_context out.po_unit.cu_context vs
                 vs0 /\
               (!fuel fuel' post tpost.
                  run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                  run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
                  tpost.vs_returndata = post.vs_returndata) /\
               (fin = asm_opt_finalizer ==>
                  code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                                      ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
               ((o1_lowered_inv out.po_unit.cu_context vs0 /\
                 (fin = asm_opt_finalizer ==>
                    code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
                ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                   mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                             lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                     out.po_unit.cu_context vs0) /\
                 !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                        ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) /\
            source_unit_execution_correct_at marks tops ret am txp unit vs))
    ==>
    frame_resource_starved es r es' \/
    call_result_rel_guarded tops am txp es r es'
``;

val vyper_call_correct_from_gas_link_new = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp r es'.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    external_return_type tops tx.function_name = ret /\
    run_call es = SOME (r, es') /\
    (frame_resource_starved es r es' \/
     gas_readings_rel (gas_readings es)
       (\gs. call_storage_ok am txp (MAP SND (call_trace es)) gs ==>
          ?vs marks tail.
            gs = gas_explicit marks vs.vs_gas_readings ++ tail /\
            raw_variant fmp vs vs0 /\
            (!H:(bool # bytes32 # type_value) list # num list.
               (?fr. terminates (run_context fr unit.cu_context vs)) /\
               raw_unit_memory_ok unit.cu_context vs /\
               ptr_discipline 0 unit.cu_context vs /\
               taint_within
                 (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                 unit.cu_context vs /\
               mem_inv dload_offset_ok unit.cu_context vs /\
               mem_inv dload_headroom_ok unit.cu_context vs /\
               mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
                 s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
                 unit.cu_context vs ==>
               (ctx_sim
                 (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
                 unit.cu_context out.po_unit.cu_context vs
                 vs0 /\
               (!fuel fuel' post tpost.
                  run_context fuel unit.cu_context vs = Abort Revert_abort post /\
                  run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
                  tpost.vs_returndata = post.vs_returndata) /\
               (fin = asm_opt_finalizer ==>
                  code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                                      ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
               ((o1_lowered_inv out.po_unit.cu_context vs0 /\
                 (fin = asm_opt_finalizer ==>
                    code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
                ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
                   mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                             lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                     out.po_unit.cu_context vs0) /\
                 !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                        ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) \/
              ((!fuel. terminates (run_context fuel unit.cu_context vs) ==>
                  ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) /\
                ?exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs)) /\
            source_unit_execution_correct_at marks tops ret am txp unit vs))
    ==>
    frame_resource_starved es r es' \/
    call_result_rel_guarded tops am txp es r es'
``;

val () = as_derived "vyper_call_correct_from_gas_link"
  (with_alternative ``?exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs`` vyper_call_correct_from_gas_link_old) vyper_call_correct_from_gas_link_new;
val () = which "vyper_call_correct_from_gas_link" (concl e2eCorrectnessTheory.vyper_call_correct_from_gas_link) vyper_call_correct_from_gas_link_old vyper_call_correct_from_gas_link_new;
val () = print_text "vyper_call_correct_from_gas_link, NEW" (close_tm vyper_call_correct_from_gas_link_new);

(* lowering/e2eCorrectnessScript.sml:1044-1108 at fe4876e892. *)
val vyper_call_correct_at_marks_own_old = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp vs marks.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    external_return_type tops tx.function_name = ret /\
    raw_variant fmp vs vs0 /\
    (!H:(bool # bytes32 # type_value) list # num list.
       (?fr. terminates (run_context fr unit.cu_context vs)) /\
       raw_unit_memory_ok unit.cu_context vs /\
       ptr_discipline 0 unit.cu_context vs /\
       taint_within
         (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
         unit.cu_context vs /\
       mem_inv dload_offset_ok unit.cu_context vs /\
       mem_inv dload_headroom_ok unit.cu_context vs /\
       mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
         s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
         unit.cu_context vs ==>
       ctx_sim
         (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
         unit.cu_context out.po_unit.cu_context vs
         vs0 /\
       (!fuel fuel' post tpost.
          run_context fuel unit.cu_context vs = Abort Revert_abort post /\
          run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
          tpost.vs_returndata = post.vs_returndata) /\
       (fin = asm_opt_finalizer ==>
          code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                              ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
       ((o1_lowered_inv out.po_unit.cu_context vs0 /\
         (fin = asm_opt_finalizer ==>
            code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
        ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
           mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
             out.po_unit.cu_context vs0) /\
         !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) /\
    source_unit_execution_correct_at marks tops ret am txp unit vs
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       !tail.
         call_storage_ok am txp (MAP SND (call_trace es))
           (gas_explicit marks vs.vs_gas_readings ++ tail) ==>
         call_result_rel_at (gas_explicit marks vs.vs_gas_readings ++ tail)
           tops am txp es r es')
``;

val vyper_call_correct_at_marks_own_new = ``
  !fin policy tops deploy_bc runtime_bc rpolicy unit out prog prog' cp
   am tx txp ret es vs0 fmp vs marks.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    supported_program tops /\
    source_typing_ok tops am txp /\
    call_state_rel tops (assemble prog') am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    resolve_o1_policy policy = SOME rpolicy /\
    lower_vyper_runtime_unit tops rpolicy = SOME unit /\
    o1PipelineCorrect$o1_pipeline rpolicy unit = SOME out /\
    codegen_assembly rpolicy out.po_unit = SOME prog /\
    generate_context_plan out.po_unit.cu_context = SOME cp /\
    fin rpolicy prog = SOME prog' /\
    vs0 = opt_entry_state_own prog prog' cp es /\
    txp = tx with code := vs0.vs_code /\
    fmp_variant_room (SOME fmp) out.po_unit.cu_context vs0 /\
    w2n fmp < 2 ** 254 /\
    unit_alloca_budget unit.cu_context +
      32 * ctx_dload_count unit.cu_context <= w2n fmp /\
    external_return_type tops tx.function_name = ret /\
    raw_variant fmp vs vs0 /\
    (!H:(bool # bytes32 # type_value) list # num list.
       (?fr. terminates (run_context fr unit.cu_context vs)) /\
       raw_unit_memory_ok unit.cu_context vs /\
       ptr_discipline 0 unit.cu_context vs /\
       taint_within
         (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
         unit.cu_context vs /\
       mem_inv dload_offset_ok unit.cu_context vs /\
       mem_inv dload_headroom_ok unit.cu_context vs /\
       mem_inv (\ctx fn inst s. inst_dload_in_section inst s /\
         s.vs_code = vs.vs_code /\ s.vs_data_section = vs.vs_data_section)
         unit.cu_context vs ==>
       (ctx_sim
         (cx_dead H (initial_evaluation_context am.sources am.layouts txp NONE))
         unit.cu_context out.po_unit.cu_context vs
         vs0 /\
       (!fuel fuel' post tpost.
          run_context fuel unit.cu_context vs = Abort Revert_abort post /\
          run_context fuel' out.po_unit.cu_context vs0 = Abort Revert_abort tpost ==>
          tpost.vs_returndata = post.vs_returndata) /\
       (fin = asm_opt_finalizer ==>
          code_end_offset_ok (\ctx fn inst s. raw_reachable vs0 ctx fn inst s /\
                              ~in_static_abort_prefix fn s) out.po_unit.cu_context) /\
       ((o1_lowered_inv out.po_unit.cu_context vs0 /\
         (fin = asm_opt_finalizer ==>
            code_end_offset_ok (raw_reachable vs0) out.po_unit.cu_context)) \/
        ((?eom. max_live_eom out.po_unit.cu_context = SOME eom /\
           mem_inv (\ctx fn inst s. in_static_abort_prefix fn s \/
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
             out.po_unit.cu_context vs0) /\
         !fuel. terminates (run_context fuel unit.cu_context vs) ==>
                ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u))) \/
      ((!fuel. terminates (run_context fuel unit.cu_context vs) ==>
          ?u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) /\
        ?r' es''. run_call es = SOME (r',es'') /\ ?exc rdata lgs. frame_outcome es r' es'' (SOME exc) rdata lgs)) /\
    source_unit_execution_correct_at marks tops ret am txp unit vs
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       !tail.
         call_storage_ok am txp (MAP SND (call_trace es))
           (gas_explicit marks vs.vs_gas_readings ++ tail) ==>
         call_result_rel_at (gas_explicit marks vs.vs_gas_readings ++ tail)
           tops am txp es r es')
``;

val () = as_derived "vyper_call_correct_at_marks_own"
  (with_alternative ``?r' es''. run_call es = SOME (r',es'') /\ ?exc rdata lgs. frame_outcome es r' es'' (SOME exc) rdata lgs`` vyper_call_correct_at_marks_own_old) vyper_call_correct_at_marks_own_new;
val () = which "vyper_call_correct_at_marks_own" (concl e2eCorrectnessTheory.vyper_call_correct_at_marks_own) vyper_call_correct_at_marks_own_old vyper_call_correct_at_marks_own_new;
val () = print_text "vyper_call_correct_at_marks_own, NEW" (close_tm vyper_call_correct_at_marks_own_new);

(* Item (i): the alternative each new text adds, against h1's alternative in
   the signed gas link definition's whole-run clause.  h1's new body is a
   byte copy of createSecondChangeTextsScript.sml (0e2d3fd404).  The
   alternative is the one conjunction whose right conjunct is the frame
   failure and whose left conjunct is the halting line;
   vyper_call_correct_at_marks_own's binds the call result under
   run_call, so that binder and its run_call conjunct are taken off and the
   result names renamed before the comparison. *)
val gaslink_new = ``
∀fin policy tops runtime_bc am tx ret es r es'.
  vyper_call_staging fin policy tops runtime_bc am tx ret es ∧
  s1_request_prefix tops ∧ run_call es = SOME (r,es') ∧
  ¬frame_resource_starved es r es' ⇒
  gas_readings_rel (gas_readings es)
    (λgs.
       ∃rpolicy unit out prog prog' cp fmp vs marks tail.
         gs = gas_explicit marks vs.vs_gas_readings ⧺ tail ∧
         resolve_o1_policy policy = SOME rpolicy ∧
         lower_vyper_runtime_unit tops rpolicy = SOME unit ∧
         o1_pipeline rpolicy unit = SOME out ∧
         codegen_assembly rpolicy out.po_unit = SOME prog ∧
         generate_context_plan out.po_unit.cu_context = SOME cp ∧
         fin rpolicy prog = SOME prog' ∧ runtime_bc = assemble prog' ∧
         fmp_variant_room (SOME fmp) out.po_unit.cu_context
           (opt_entry_state_own prog prog' cp es) ∧ w2n fmp < 2 ** 254 ∧
         unit_alloca_budget unit.cu_context +
         32 * ctx_dload_count unit.cu_context ≤ w2n fmp ∧
         raw_variant fmp vs (opt_entry_state_own prog prog' cp es) ∧
         (∀H'.
            (∃fr. terminates (run_context fr unit.cu_context vs)) ∧
            raw_unit_memory_ok unit.cu_context vs ∧
            ptr_discipline 0 unit.cu_context vs ∧
            taint_within
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context vs ∧
            mem_inv dload_offset_ok unit.cu_context vs ∧
            mem_inv dload_headroom_ok unit.cu_context vs ∧
            mem_inv
              (λctx fn inst s.
                 inst_dload_in_section inst s ∧ s.vs_code = vs.vs_code ∧
                 s.vs_data_section = vs.vs_data_section) unit.cu_context vs ⇒
            ctx_sim
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context out.po_unit.cu_context vs
              (opt_entry_state_own prog prog' cp es) ∧
            (∀fuel fuel' post tpost.
               run_context fuel unit.cu_context vs = Abort Revert_abort post ∧
               run_context fuel' out.po_unit.cu_context
                 (opt_entry_state_own prog prog' cp es) =
               Abort Revert_abort tpost ⇒
               tpost.vs_returndata = post.vs_returndata) ∧
            ctx_abort_rq
              (cx_dead H'
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) unit.cu_context out.po_unit.cu_context vs
              (opt_entry_state_own prog prog' cp es) ∧
            (fin = asm_opt_finalizer ⇒
             code_end_offset_ok
               (λctx fn inst s.
                  raw_reachable (opt_entry_state_own prog prog' cp es) ctx fn
                    inst s ∧ ¬in_static_abort_prefix fn s)
               out.po_unit.cu_context) ∧
            (o1_lowered_inv out.po_unit.cu_context
               (opt_entry_state_own prog prog' cp es) ∧
             (fin = asm_opt_finalizer ⇒
              code_end_offset_ok
                (raw_reachable (opt_entry_state_own prog prog' cp es))
                out.po_unit.cu_context) ∨
             (∃eom.
                max_live_eom out.po_unit.cu_context = SOME eom ∧
                mem_inv
                  (λctx fn inst s.
                     in_static_abort_prefix fn s ∨
                     lowered_mem_ok eom (w2n s.vs_initial_fmp) ctx fn inst s)
                  out.po_unit.cu_context
                  (opt_entry_state_own prog prog' cp es)) ∧
             ∀fuel.
               terminates (run_context fuel unit.cu_context vs) ⇒
               ∃u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) ∨
            (∀fuel.
               terminates (run_context fuel unit.cu_context vs) ⇒
               ∃u. run_context fuel unit.cu_context vs = Abort ExHalt_abort u) ∧
            ∃exc rdata lgs. frame_outcome es r es' (SOME exc) rdata lgs) ∧
         source_unit_execution_correct_at marks tops ret am
           (tx with code := (opt_entry_state_own prog prog' cp es).vs_code)
           unit vs ∧
         ∀tail' res am' rqs obs obs_pre rq outcome sfx H.
           call_external_trace (SOME vs.vs_outcomes)
             (gas_explicit marks vs.vs_gas_readings ⧺ tail') am
             (tx with code := (opt_entry_state_own prog prog' cp es).vs_code) =
           (res,am',rqs,obs) ∧ ¬source_exempt tops (res,am',rqs) ∧
           obs = obs_pre ⧺ StorageOutcome rq outcome::sfx ∧
           valid_horizon
             (initial_evaluation_context am.sources am.layouts
                (tx with
                 code := (opt_entry_state_own prog prog' cp es).vs_code) NONE)
             (initial_state am []) H obs_pre ⇒
           (computed_precompile rq ⇒
            outcome.co_accounts = rq.cr_accounts ∧
            outcome.co_tStorage = rq.cr_tStorage) ∧
           (¬computed_precompile rq ⇒
            recorded_outcomes_count obs_pre < LENGTH rqs ∧
            rqs❲recorded_outcomes_count obs_pre❳ = rq ∧
            raw_safe_rq_upto
              (cx_dead H
                 (initial_evaluation_context am.sources am.layouts
                    (tx with
                     code := (opt_entry_state_own prog prog' cp es).vs_code)
                    NONE)) 0 (recorded_outcomes_count obs_pre)
              unit.cu_context vs ∧
            (∃fn inst s fuel s'.
               raw_reachable vs unit.cu_context fn inst s ∧
               inst.inst_opcode ≠ INVOKE ∧
               LENGTH s.vs_requests = recorded_outcomes_count obs_pre ∧
               step_inst fuel unit.cu_context inst s = OK s' ∧
               recorded_outcomes_count obs_pre < LENGTH s'.vs_requests ∧
               request_agree H tx.target rq
                 s'.vs_requests❲recorded_outcomes_count obs_pre❳ ∧
               outcome =
               (if s.vs_outcomes = [] then failed_outcome rq
                else HD s.vs_outcomes) ∧
               ((∃fn' inst' t fuel' t'.
                   raw_reachable (opt_entry_state_own prog prog' cp es)
                     out.po_unit.cu_context fn' inst' t ∧
                   inst'.inst_opcode ≠ INVOKE ∧
                   LENGTH t.vs_requests = recorded_outcomes_count obs_pre ∧
                   step_inst fuel' out.po_unit.cu_context inst' t = OK t' ∧
                   recorded_outcomes_count obs_pre < LENGTH t'.vs_requests ∧
                   request_agree_except
                     (cx_dead H
                        (initial_evaluation_context am.sources am.layouts
                           (tx with
                            code :=
                              (opt_entry_state_own prog prog' cp es).vs_code)
                           NONE))
                     s'.vs_requests❲recorded_outcomes_count obs_pre❳
                     t'.vs_requests❲recorded_outcomes_count obs_pre❳ ∧
                   t.vs_outcomes = s.vs_outcomes) ∨
                recorded_outcomes_count obs_pre < LENGTH (call_requests es) ∧
                request_agree_except
                  (cx_dead H
                     (initial_evaluation_context am.sources am.layouts
                        (tx with
                         code :=
                           (opt_entry_state_own prog prog' cp es).vs_code)
                        NONE))
                  s'.vs_requests❲recorded_outcomes_count obs_pre❳
                  (call_requests es)❲recorded_outcomes_count obs_pre❳ ∧
                s.vs_outcomes ≠ [] ∧
                MEM
                  ((call_requests es)❲recorded_outcomes_count obs_pre❳,
                   HD s.vs_outcomes) (call_trace es))) ∧
            ∃eom.
              max_live_eom out.po_unit.cu_context = SOME eom ∧
              (∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                 joint_trace (opt_entry_state_own prog prog' cp es)
                   out.po_unit.cu_context q0 evs qs qlast ∧ j ≤ LENGTH evs ∧
                 (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
                 request_cut (recorded_outcomes_count obs_pre) s ∧
                 ¬in_static_abort_prefix fn s ∧
                 (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                    i < j ∧
                    (q0::qs)❲i❳ =
                    JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
                    lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                      out.po_unit.cu_context fn1 inst1 s1) ⇒
                 lowered_mem_ok eom (w2n s.vs_initial_fmp)
                   out.po_unit.cu_context fn inst s ∨
                 ∃pad.
                   create_halt_exempt
                     (lowered_mem_fact eom out.po_unit.cu_context) fn
                     (s with
                      <|vs_gas_readings := s.vs_gas_readings ⧺ pad;
                        vs_outcomes :=
                          TAKE
                            (recorded_outcomes_count obs_pre −
                             LENGTH s.vs_requests) s.vs_outcomes|>)) ∧
              ∀q0 evs qs qlast j stk PG G tn fn inst s oms om hs h.
                joint_trace (opt_entry_state_own prog prog' cp es)
                  out.po_unit.cu_context q0 evs qs qlast ∧ j ≤ LENGTH evs ∧
                (q0::qs)❲j❳ = JointConfig stk PG G tn fn inst s oms om hs h ∧
                request_cut (recorded_outcomes_count obs_pre) s ∧
                ¬in_static_abort_prefix fn s ∧
                (∀i stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1.
                   i < j ∧
                   (q0::qs)❲i❳ =
                   JointConfig stk1 PG1 G1 tn1 fn1 inst1 s1 oms1 om1 hs1 h1 ⇒
                   lowered_mem_ok eom (w2n s1.vs_initial_fmp)
                     out.po_unit.cu_context fn1 inst1 s1) ⇒
                code_end_offset_ok
                  (λc fn' inst' u. fn' = fn ∧ inst' = inst ∧ u = s)
                  out.po_unit.cu_context))
``;

fun is_frame_failure t =
  is_exists t andalso
  can (find_term (fn x => is_const x andalso fst (dest_const x) = "frame_outcome")) t;
fun alternative label t =
  case find_terms (fn x => is_conj x andalso is_forall (fst (dest_conj x)) andalso
                           is_frame_failure (snd (dest_conj x))) t of
      [a] => a
    | xs => raise Fail (label ^ ": " ^ Int.toString (length xs) ^ " alternatives");
val h1_alt = alternative "h1" gaslink_new;
val () = print_text "h1: the alternative" (close_tm h1_alt);
fun compare label a =
  if aconv a h1_alt then print (label ^ ": ALTERNATIVE IS H1'S TERM\n")
  else raise Fail (label ^ ": alternative differs from h1's");
val () = compare "call_pipeline_gas_link" (alternative "call_pipeline_gas_link" call_pipeline_gas_link_new);
val () = compare "vyper_call_correct_from_gas_link"
  (alternative "vyper_call_correct_from_gas_link" vyper_call_correct_from_gas_link_new);
val marks_alt = alternative "vyper_call_correct_at_marks_own" vyper_call_correct_at_marks_own_new;
val () = print_text "vyper_call_correct_at_marks_own: the alternative" (close_tm marks_alt);
val marks_unbound =
  let
    val (halt, framed) = dest_conj marks_alt
    val (vs, b) = strip_exists framed
    val (call, frame) = dest_conj b
    val r = mk_var ("r", type_of (hd vs))
    val es' = mk_var ("es'", type_of (hd (tl vs)))
    val () = if is_eq call andalso fst (dest_const (fst (strip_comb (lhs call)))) = "run_call"
             then () else raise Fail "run_call conjunct not as read"
  in mk_conj (halt, subst [hd vs |-> r, hd (tl vs) |-> es'] frame) end;
val () = compare "vyper_call_correct_at_marks_own, run_call binder off" marks_unbound;

(* Where the whole-run code-end line sits relative to the frame
   alternative: the alternative is the right disjunct beside the block, the
   line is a conjunct of the block (the left disjunct), and the alternative
   itself names no code-end fact. *)
fun has_code_end t =
  can (find_term (fn x => is_const x andalso fst (dest_const x) = "code_end_offset_ok")) t;
fun placement label alt t =
  case find_terms (fn x => is_disj x andalso aconv (snd (dest_disj x)) alt) t of
      [d] =>
        if has_code_end (fst (dest_disj d)) andalso not (has_code_end alt)
        then print (label ^ ": CODE-END LINE IS IN THE BLOCK BESIDE THE FRAME ALTERNATIVE, NOT IN IT\n")
        else raise Fail (label ^ ": placement not as read")
    | ds => raise Fail (label ^ ": " ^ Int.toString (length ds) ^ " parent disjunctions");
val () = placement "h1 (call_guard_gas_link_stmt_def, new body)" h1_alt gaslink_new;
val () = placement "call_pipeline_gas_link, NEW"
  (alternative "call_pipeline_gas_link" call_pipeline_gas_link_new) call_pipeline_gas_link_new;
val () = placement "vyper_call_correct_from_gas_link, NEW"
  (alternative "vyper_call_correct_from_gas_link" vyper_call_correct_from_gas_link_new)
  vyper_call_correct_from_gas_link_new;
val () = placement "vyper_call_correct_at_marks_own, NEW" marks_alt vyper_call_correct_at_marks_own_new;
