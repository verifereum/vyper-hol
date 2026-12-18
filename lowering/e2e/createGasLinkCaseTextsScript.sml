Theory createGasLinkCaseTexts
Ancestors
  e2eCorrectness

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
