(*
 * Scratch texts for the positions of the O2 gas stretch stage: the bridge
 * from one state in one context to mid_fn_rel, and the event half of its
 * premise from a per-pass certificate.  Every Theorem below is cheated: it is
 * a statement to be supplied, not a result.
 *)
Theory o2StretchStageBridge
Ancestors
  o2MiddleStretchDefs midRu45Padding ctxLookupAgree gasEventPadding gasEvents
  gasCount o1PassLift venomExecSemantics venomInst venomState relation list

(* ===== The bridge ===== *)

(* Same-context runs from one entry state, restarted at the new function's
   entry label, against every replacement reading list that pads its events
   and agrees on the tail give the middle contract with nothing deleted
   between two contexts that agree on everything the new function can call.
   Event equality is asked at one fuel only: runs_rel and gas_events_fuel_extension
   carry it to any two fuels at which both runs exit normally.
   PLACEHOLDER here: this statement is proved at 353c0ed933b8, over lemmas that
   are not in this base; at the join take that proof. *)
Theorem mid_fn_rel_padded_bridge:
  (!s l rs.
     fn_entry_state f s /\ fn_entry_label f' = SOME l /\ Guard X f s /\
     (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
               s.vs_gas_readings rs) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        DROP (gas_count_blocks fuel X f s) s.vs_gas_readings =
        DROP (gas_count_blocks fuel X f s) rs) ==>
     runs_rel mid_res (\fuel. run_blocks fuel X f s)
       (\fuel. run_blocks fuel X f'
                 (s with <| vs_current_bb := l; vs_gas_readings := rs |>)) /\
     (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
              (?u. run_blocks fuel X f s = Halt u)) ==>
        gas_events_blocks fuel X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s) /\
     (!fuel. ?fuel' extra.
        gas_events_blocks fuel' X f'
          (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
          gas_events_blocks fuel X f s ++ extra)) /\
  EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts f') /\
  EVERY (\h. EVERY (\i. i.inst_opcode <> MEMTOP) (fn_insts h)) X.ctx_functions /\
  ctx_agree R X X' /\ fn_calls_within R f' ==>
  mid_fn_rel Guard (\e. F) X X' f f'
Proof
  cheat
QED

(* ===== Events from a per-pass certificate ===== *)

(* A completed step of the block that is neither a GAS, nor a call, nor its
   terminator. *)
Definition quiet_step_def:
  quiet_step X bb v v' <=>
    ?i k w.
      get_instruction bb v.vs_inst_idx = SOME i /\
      ~is_terminator i.inst_opcode /\ ~MEM i.inst_opcode [GAS; INVOKE] /\
      step_inst k X i v = OK w /\
      v' = w with vs_inst_idx := SUC v.vs_inst_idx
End

(* The pass keeps every GAS with its id and its order: f' runs block for block
   with f, from Rb at a block's start and Rs inside it.  A quiet step of f is
   matched by quiet steps of f', none or many.  At a GAS, a call or a
   terminator of f, quiet steps take f' to the same: the same id at a GAS, the
   same callee entry state at a call, and the same kind of end. *)
Definition gas_kept_def:
  gas_kept X f f' Rb Rs <=>
    f'.fn_name = f.fn_name /\
    (!u v bb p.
       Rb u v /\ lookup_block u.vs_current_bb f.fn_blocks = SOME bb /\
       eval_phis u bb.bb_instructions = OK p ==>
       ?bb' q.
         lookup_block v.vs_current_bb f'.fn_blocks = SOME bb' /\
         eval_phis v bb'.bb_instructions = OK q /\
         Rs bb bb'
           (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
           (q with vs_inst_idx := phi_prefix_length bb'.bb_instructions)) /\
    (!bb bb' u v u'.
       Rs bb bb' u v /\ quiet_step X bb u u' ==>
       ?v'. RTC (quiet_step X bb') v v' /\ Rs bb bb' u' v') /\
    !bb bb' u v i.
      Rs bb bb' u v /\ get_instruction bb u.vs_inst_idx = SOME i /\
      (is_terminator i.inst_opcode \/ MEM i.inst_opcode [GAS; INVOKE]) ==>
      ?v1 j.
        RTC (quiet_step X bb') v v1 /\
        get_instruction bb' v1.vs_inst_idx = SOME j /\
        (is_terminator j.inst_opcode <=> is_terminator i.inst_opcode) /\
        (i.inst_opcode = GAS ==> j.inst_opcode = GAS /\ j.inst_id = i.inst_id) /\
        (!nm ops callee args.
           i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm, ops) /\
           lookup_function nm X.ctx_functions = SOME callee /\
           eval_operands ops u = SOME args ==>
           j.inst_opcode = INVOKE /\
           ?ops' args'.
             decode_invoke j = SOME (nm, ops') /\
             eval_operands ops' v1 = SOME args' /\
             setup_callee callee args' v1 = setup_callee callee args u) /\
        !k.
          case step_inst k X i u of
            OK w =>
              ?w'. step_inst k X j v1 = OK w' /\
                   if is_terminator i.inst_opcode then
                     w'.vs_halted = w.vs_halted /\ (~w.vs_halted ==> Rb w w')
                   else
                     Rs bb bb' (w with vs_inst_idx := SUC u.vs_inst_idx)
                               (w' with vs_inst_idx := SUC v1.vs_inst_idx)
          | Halt _ => ?w'. step_inst k X j v1 = Halt w'
          | IntRet _ _ => ?ir w'. step_inst k X j v1 = IntRet ir w'
          | _ => T
End

(* The two event clauses of mid_fn_rel_padded_bridge's premise.
   finite_prefix_gas_replay moves the source's prefix to the list rs
   first, so the certificate is used at one reading list on both sides;
   finite_prefix_padded_memory is the bridge's own.  The seven positions it
   serves: PhiElimination at 40 and 51, SCCP at 41, BranchOptimization at 46,
   AffineFolding at 47 and AssignElimination at 52 and 54. *)
Theorem gas_kept_events:
  gas_kept X f f' Rb Rs /\
  Rb (s with vs_gas_readings := rs)
     (s with <| vs_current_bb := l; vs_gas_readings := rs |>) /\
  (!fuel. gas_event_pad (\e. F) (gas_events_blocks fuel X f s)
            s.vs_gas_readings rs) ==>
  (!fuel. ((?ir u. run_blocks fuel X f s = IntRet ir u) \/
           (?u. run_blocks fuel X f s = Halt u)) ==>
     gas_events_blocks fuel X f'
       (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
       gas_events_blocks fuel X f s) /\
  (!fuel. ?fuel' extra.
     gas_events_blocks fuel' X f'
       (s with <| vs_current_bb := l; vs_gas_readings := rs |>) =
       gas_events_blocks fuel X f s ++ extra)
Proof
  cheat
QED
