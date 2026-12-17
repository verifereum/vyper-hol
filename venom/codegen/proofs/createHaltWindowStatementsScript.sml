Theory createHaltWindowStatements
Ancestors
  createHaltDefs decodeReadHandoff codegenStaticAbortCutSim asmRunBounded
  fnBlockBodySteps venomCallOracleDefs

val _ = Parse.hide "cp";

val window_test = “\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint cp i u”;

fun body_inv prefix remaining idx plan vstate astate =
  “body_plan_inv_reloc rp unit cp prog ctx lo o2pc fi fn r lv dfg cfg ch
      growth sb ctr fn_ops ps_end bb ps_l h promised ps_dfs block_ops ps_dfs_after
      ps_after ^prefix ^remaining ^idx ^plan pc0 ^vstate ^astate ra pc_ret rest mem0”;

val invariant = body_inv “prefix:stack_op list” “remaining:stack_op list” “k:num” “ps:plan_state”
                         “u:venom_state” “a:asm_state”;
val advanced = body_inv “(prefix:stack_op list) ++ emitted” “tail:stack_op list” “SUC k”
                         “ps':plan_state” “v:venom_state” “b:asm_state”;

Definition window_asm_create_def:
  window_asm_create inst =
    AsmOp (if inst.inst_opcode = CREATE2 then "CREATE2" else "CREATE")
End

val window_induction = “
  ^invariant /\
  create_halt_run ^window_test fn bb j tv u ==>
  ?m cut v tv'.
    asm_steps lo o2pc prog m a = AsmOK cut /\
    k <= v.vs_inst_idx /\ v.vs_inst_idx <= j /\
    create_halt_run ^window_test fn bb j tv' v /\
    cut.as_requests = v.vs_requests /\
    u.vs_requests <<= v.vs_requests /\
    ((?inst post out.
       v.vs_inst_idx = j /\ get_instruction bb j = SOME inst /\
       MEM inst.inst_opcode [CREATE; CREATE2] /\
       block_step bb v = (Abort ExHalt_abort post,T) /\
       cut.as_pc < LENGTH prog /\ EL cut.as_pc prog = window_asm_create inst /\
       asm_steps lo o2pc prog 1 cut = AsmFault out /\
       out.as_requests = post.vs_requests /\ post.vs_requests = v.vs_requests) \/
     (?n post out.
       exec_block fuel ctx bb v = Abort Revert_abort post /\
       asm_steps lo o2pc prog n cut = AsmRevert out /\
       out.as_requests = post.vs_requests /\ post.vs_requests = v.vs_requests) \/
     (?inst n post out.
       v.vs_inst_idx < j /\ get_instruction bb v.vs_inst_idx = SOME inst /\
       inst.inst_opcode = ASSERT_UNREACHABLE /\
       block_step bb v = (Abort ExHalt_abort post,T) /\
       exec_block fuel ctx bb v = Abort ExHalt_abort post /\
       asm_steps lo o2pc prog n cut = AsmFault out /\
       out.as_pc < LENGTH prog /\ EL out.as_pc prog = AsmOp "INVALID" /\
       out.as_requests = post.vs_requests /\ post.vs_requests = v.vs_requests))”;

val window_replaced_read = “
  ^invariant /\
  get_instruction bb k = SOME inst /\ k < j /\
  MEM inst.inst_opcode [MLOAD; ILOAD; SHA3] /\ inst.inst_outputs = [dest] /\
  ~((^window_test) fn inst u) /\ block_step bb u = (OK src,F) /\
  (!w. create_halt_run ^window_test fn bb j (dest INSERT tv) (update_var dest w src)) ==>
  ?emitted tail ps' v b m mid loaded w stk.
    asm_steps lo o2pc prog m a = AsmOK mid /\
    mid.as_pc < LENGTH prog /\
    EL mid.as_pc prog = AsmOp (if inst.inst_opcode = SHA3 then "SHA3" else "MLOAD") /\
    asm_steps lo o2pc prog 1 mid = AsmOK loaded /\ loaded.as_stack = w :: stk /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp emitted)) a = AsmOK b /\
    v = update_var dest w src /\ ^advanced /\
    create_halt_run ^window_test fn bb j (dest INSERT tv) v /\
    b.as_requests = v.vs_requests /\ v.vs_requests = u.vs_requests”;

val create_request = “
  eval_operands inst.inst_operands u =
    SOME (value :: create_off :: create_size :: (case salt of NONE => [] | SOME w => [w])) /\
  ((inst.inst_opcode = CREATE /\ salt = NONE) \/
   (inst.inst_opcode = CREATE2 /\ IS_SOME salt)) /\
  rq = venom_create_request u value create_off create_size salt”;

val window_returning_create = “
  ^invariant /\ get_instruction bb k = SOME inst /\ k < j /\ ^create_request /\
  source_memory_reads_disjoint cp inst u /\
  block_step bb u = (OK v,F) /\ create_halt_run ^window_test fn bb j tv v ==>
  ?emitted tail ps' b m mid cut.
    asm_steps lo o2pc prog m a = AsmOK mid /\
    mid.as_pc < LENGTH prog /\ EL mid.as_pc prog = window_asm_create inst /\
    asm_steps lo o2pc prog 1 mid = AsmOK cut /\
    mid.as_requests = u.vs_requests /\
    cut.as_requests = record_request rq u.vs_requests /\
    asm_steps lo o2pc prog (LENGTH (execute_plan cp.cp_initial_fmp emitted)) a = AsmOK b /\
    ^advanced /\ b.as_requests = v.vs_requests /\
    v.vs_requests = cut.as_requests”;

val window_decoder_exit = “
  ^invariant /\ get_instruction bb k = SOME inst /\ decode_read_at fn inst u ==>
  ?n post out.
    exec_block fuel ctx bb u = Abort Revert_abort post /\
    asm_steps lo o2pc prog n a = AsmRevert out /\
    venom_asm_terminal_rel post out /\
    out.as_requests = post.vs_requests /\ post.vs_requests = u.vs_requests”;

val window_halting_create = “
  ^invariant /\ get_instruction bb k = SOME inst /\
  MEM inst.inst_opcode [CREATE; CREATE2] /\
  source_memory_reads_disjoint cp inst u /\ block_step bb u = (Abort ExHalt_abort v,T) ==>
  ?m cut out.
    asm_steps lo o2pc prog m a = AsmOK cut /\
    cut.as_pc < LENGTH prog /\ EL cut.as_pc prog = window_asm_create inst /\
    asm_steps lo o2pc prog 1 cut = AsmFault out /\
    venom_asm_terminal_rel v out /\
    out.as_requests = v.vs_requests /\ v.vs_requests = u.vs_requests”;

fun window_cut tm =
  let
    val (qs, body) = strip_exists tm
  in
    case strip_conj body of
      [numeric, symbolic, frame, sym_frame, cert, requests] =>
        if is_disj cert andalso
           same_const (fst (strip_comb (lhand cert))) “in_static_abort_prefix”
        then
          let
            val [cut_fn, cut_vs] = snd (strip_comb (lhand cert))
            val (_, conditional_args) = strip_comb frame
            val args = List.drop (conditional_args, 3)
            val cp = List.nth (args, 2)
            val cut = rand (lhand requests)
            val plan_args = List.filter (fn a => not (is_var a andalso fst (dest_var a) = "Inv")) args
            val plan_frame = list_mk_comb (“body_plan_inv_reloc”, plan_args)
            val window = “create_halt_exempt
              (\fn i u. decode_read_at fn i u \/ source_memory_reads_disjoint ^cp i u)
              ^cut_fn ^cut_vs”
          in
            SOME (list_mk_exists (qs, list_mk_conj
              [numeric, symbolic, plan_frame, sym_frame, window, requests,
               “(^cut).as_requests = (^cut_vs).vs_requests”]))
          end
        else NONE
    | _ => NONE
  end;

fun widen_cut tm =
  case window_cut tm of
    SOME arm => mk_disj (tm, arm)
  | NONE =>
      if is_abs tm then
        let val (v, b) = dest_abs tm in mk_abs (v, widen_cut b) end
      else if is_comb tm then
        let val (f, x) = dest_comb tm in mk_comb (widen_cut f, widen_cut x) end
      else tm;

val stopped_fn_simulations_window_mode =
  widen_cut (concl stopped_fn_simulations_mode);

val _ =
  if aconv stopped_fn_simulations_window_mode (concl stopped_fn_simulations_mode) orelse
     not (null (free_vars stopped_fn_simulations_window_mode))
  then raise Fail "stopped-run window arm is missing or has free variables"
  else ();
