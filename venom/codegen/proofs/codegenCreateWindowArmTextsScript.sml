Theory codegenCreateWindowArmTexts
Ancestors
  fnFrameRequestPrefixOpt asmFinalizerPrefixOwn asmFinalizerPrefixFrame
  createHaltRequestIndependence createHaltDefs venomExecSemantics venomState
  relation list rich_list

fun var_named tm n = valOf (List.find (fn v => fst (dest_var v) = n) (free_vars tm));
fun print_text name tm =
  (print ("\n=== " ^ name ^ " ===\n"); print_term tm; print "\n");

val consumer_c = concl (SPEC_ALL codegen_request_source_window_own);
val prog = var_named consumer_c "prog";
val env = var_named consumer_c "env";
val vs0 = var_named consumer_c "vs0";
val es0 = var_named consumer_c "es0";
val own = mk_var ("own", type_of ``(^vs0).vs_code``);

(* Every GAS the symbolic run on prog from s reaches has a reading left. *)
fun readiness env own s = ``
  !n a. sym_steps_own ^prog ^env ^own n ^s = SymOK a /\
        a.sym_base.as_pc < LENGTH ^prog /\ EL a.sym_base.as_pc ^prog = AsmOp "GAS" ==>
        a.sym_base.as_gas_readings <> []``;

(* 1. The consumer with whole-run readiness on prog as its one new hypothesis. *)
val consumer_ready = readiness env ``(^vs0).vs_code`` ``sym_init (entry_asm_state ^vs0 ^es0)``;
val consumer_text =
  let val (ante, c) = dest_imp consumer_c
  in mk_imp (mk_conj (ante, consumer_ready), c) end;

(* 2. The same at the reader's instance, from the finalizer transport and the
   frame on prog' at tail := []. *)
val reader_env = ``asm_data_env prog' (^vs0).vs_code``;
val reader_ready_text = ``
  fin IN accepted_finalizers /\ fin rpolicy ^prog = SOME prog' /\
  asm_static_wf ^prog /\
  asm_frame_rel prog' (^vs0).vs_data_section ^es0 (entry_asm_state ^vs0 ^es0) ^es0 /\
  run_call ^es0 = SOME (result,final) /\ ~frame_resource_starved ^es0 result final ==>
  ^(subst [env |-> reader_env] consumer_ready)``;

(* The window step of independence's statement; on the path, a GAS has a
   reading left. *)
val M = mk_var ("M", ``:ir_function -> instruction -> venom_state -> bool``);
val window_step = ``
  \a b. ?i u. get_instruction bb a.vs_inst_idx = SOME i /\
    ((MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      (!e c. block_step bb a <> (Error e, c)) /\ b = next_inst a) \/
     (~MEM i.inst_opcode [ASSERT; ASSERT_UNREACHABLE] /\
      block_step bb a = (OK u, F) /\
      (b = u \/
       ?out w. Eff_MEMORY IN read_effects i.inst_opcode /\ ~^M fn i a /\
               i.inst_outputs = [out] /\ b = update_var out w u)))``;
val ready_step = ``
  \a b. ^window_step a b /\
        !i. get_instruction bb a.vs_inst_idx = SOME i /\ i.inst_opcode = GAS ==>
            a.vs_gas_readings <> []``;
fun stretch_gas s n = ``LENGTH (FILTER (\i. i.inst_opcode = GAS)
                          (TAKE (^n - (^s).vs_inst_idx) (DROP (^s).vs_inst_idx bb.bb_instructions)))``;
fun padded u = ``^u with vs_gas_readings := (^u).vs_gas_readings ++ pad``;

(* 3a. The path-wise motive: the walk on the padded state, the unpadded state
   related to the assembly, the readied path in the arrival exit; M is blind
   to the pad. *)
val path_motive_text = ``
  (!f i u. ^M f i ^(padded ``u:venom_state``) <=> ^M f i u) ==>
  !tv w. create_halt_run ^M fn bb j tv w ==>
    !s prefix_ops rest_ops ps cs ss.
      w = ^(padded ``s:venom_state``) /\
      body_plan_inv_reloc rpolicy unit cpl ^prog ctx lo o2pc i fn r liveness dfg
        cfg ch growth spill_base lbl_ctr fn_ops ps_end bb ps_l h promised ps_dfs
        block_ops ps_dfs_after ps_after prefix_ops rest_ops s.vs_inst_idx ps pc0
        s cs ra pc_ret rest mem0 /\
      sym_frame_inv_own lo ^prog ^env ^own ctx cpl fn ret srest labs0 ps cs ss /\
      ^(readiness env own ``ss:sym_state``) ==>
      ?n. (?out. sym_steps_own ^prog ^env ^own n ss = SymRevert out /\
                 isPREFIX s.vs_requests out.sym_base.as_requests /\
                 out.sym_base.as_returndata = []) \/
          (?out. sym_steps_own ^prog ^env ^own n ss = SymFault out /\
                 isPREFIX s.vs_requests out.sym_base.as_requests /\
                 out.sym_base.as_returndata = []) \/
          (?c u tv' prefix_ops' rest_ops' ps' cs'.
             sym_steps_own ^prog ^env ^own n ss = SymOK c /\
             u.vs_inst_idx = j /\
             create_halt_run ^M fn bb j tv' ^(padded ``u:venom_state``) /\
             RTC ^ready_step s u /\
             body_plan_inv_reloc rpolicy unit cpl ^prog ctx lo o2pc i fn r
               liveness dfg cfg ch growth spill_base lbl_ctr fn_ops ps_end bb
               ps_l h promised ps_dfs block_ops ps_dfs_after ps_after
               prefix_ops' rest_ops' j ps' pc0 u cs' ra pc_ret rest mem0 /\
             sym_frame_inv_own lo ^prog ^env ^own ctx cpl fn ret srest labs0 ps'
               cs' c /\
             isPREFIX s.vs_requests c.sym_base.as_requests)``;

(* 3b. A block step from a state with extended readings is the step with the
   extension carried, unless a GAS meets an empty list. *)
val step_under_pad_text = ``
  (!i. get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_opcode = GAS ==>
       s.vs_gas_readings <> []) ==>
  block_step bb ^(padded ``s:venom_state``) =
  case block_step bb s of
    (OK u, b) => (OK ^(padded ``u:venom_state``), b)
  | (Halt u, b) => (Halt ^(padded ``u:venom_state``), b)
  | (Abort a u, b) => (Abort a ^(padded ``u:venom_state``), b)
  | (IntRet v u, b) => (IntRet v ^(padded ``u:venom_state``), b)
  | (Error e, b) => (Error e, b)``;

(* 3c. The readied path gives the static count up to where it ends. *)
val path_count_text = ``
  RTC ^ready_step s u ==>
  ^(stretch_gas ``s:venom_state`` ``u.vs_inst_idx``) <= LENGTH s.vs_gas_readings``;

(* 3d. Unpad for any pad, given a reading left for every GAS up to j and M
   blind to the pad. *)
val unpad_text = ``
  (!f i u. ^M f i ^(padded ``u:venom_state``) <=> ^M f i u) /\
  ^(stretch_gas ``s:venom_state`` ``j:num``) <= LENGTH s.vs_gas_readings /\
  create_halt_run ^M fn bb j tv ^(padded ``s:venom_state``) ==>
  create_halt_run ^M fn bb j tv s``;

(* 3e. A continuing block step advances the index by one. *)
val index_advance_text = ``
  block_step bb a = (OK u, F) ==> u.vs_inst_idx = a.vs_inst_idx + 1``;

val texts =
  [("codegen_request_source_window_own (readiness added)", consumer_text),
   ("reader_gas_readiness", reader_ready_text),
   ("create_halt_window_path_motive", path_motive_text),
   ("block_step_gas_readings_append", step_under_pad_text),
   ("window_path_gas_count", path_count_text),
   ("create_halt_run_unpad", unpad_text),
   ("block_step_continue_inst_idx", index_advance_text)];
val () = List.app (uncurry print_text) texts;
val () = List.app (fn (n, t) => if type_of t = bool andalso null (type_vars_in_term t) then ()
                                else raise Fail (n ^ ": not a closed-type boolean")) texts;
