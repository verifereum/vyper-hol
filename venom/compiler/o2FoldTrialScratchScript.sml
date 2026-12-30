(* Scratch, statements only: the invariant of the one-induction fold through
   walk positions 23 to 37, and the fold's return case as far as it goes.
   Row q is the caller at position q: 23 to 37 are bridged callers, 38 is the
   hand-off's real target.  Also the level caller's call entry.  Every Theorem
   is admitted. *)
Theory o2FoldTrialScratch
Ancestors
  o2FmpLoweringHandoffDefs fmpStageRel o1LowerDloadRelocationKernel
  o1LowerDloadShared ptrDiscipline contextCodegenRel dftGasFromListTraceDefs
  o1PassContract o1PassLift unitShapeDefs venomWf
  venomExecSemantics venomInst venomState finite_map pred_set list

(* One row's caller at a matched point.
   fr_prov: the bridged run's own record map.
   fr_taint: the level record under which this row's tie is read.  It is kept
     per row because each summary binds its own end record.
   fr_sites: level site to this row's address and site id.
   fr_placed: the bytes the tie's first memory line leaves out. *)
Datatype:
  fold_row = <| fr_inst : instruction; fr_state : venom_state;
                fr_prov : string |-> (num # num); fr_taint : taint;
                fr_sites : (num # num) |-> (num # num);
                fr_placed : num set |>
End

(* The tie of one row to the level caller s at instruction ei. *)
Definition fold_row_tie_def:
  fold_row_tie D ceil G ei s r <=>
    (r.fr_inst.inst_opcode = INVOKE <=> ei.inst_opcode = INVOKE) /\
    (r.fr_inst.inst_opcode = RET <=> ei.inst_opcode = RET) /\
    (ei.inst_opcode = RET ==>
       eval_operands r.fr_inst.inst_operands r.fr_state =
       eval_operands ei.inst_operands s) /\
    (!i. i < ceil /\ i NOTIN r.fr_taint.t_mem /\ i NOTIN r.fr_placed ==>
         read_byte i s.vs_memory = read_byte i r.fr_state.vs_memory) /\
    (!id b c z j.
       FLOOKUP (fmp_ld_sites r.fr_sites) id = SOME (b,c,z) /\ j < z /\
       b + j NOTIN r.fr_taint.t_mem ==>
       read_byte (b + j) s.vs_memory = read_byte (c + j) r.fr_state.vs_memory) /\
    ld_shared_agree D s.vs_call_ctx.cc_address r.fr_taint
      (s with vs_gas_readings := r.fr_state.vs_gas_readings) r.fr_state /\
    s.vs_returndata = r.fr_state.vs_returndata /\
    s.vs_call_ctx = r.fr_state.vs_call_ctx /\
    s.vs_tx_ctx = r.fr_state.vs_tx_ctx /\
    s.vs_block_ctx = r.fr_state.vs_block_ctx /\
    s.vs_labels = r.fr_state.vs_labels /\
    s.vs_data_section = r.fr_state.vs_data_section /\
    s.vs_code = r.fr_state.vs_code /\
    s.vs_prev_hashes = r.fr_state.vs_prev_hashes
End

(* The words of a matched call at a bridged row: clean at the level, tied
   through the row's sites, with the two record maps tied operand by operand. *)
Definition fold_call_words_def:
  fold_call_words G ei s r <=>
    !nm ops. decode_invoke ei = SOME (nm,ops) ==>
      ?rops args rargs.
        decode_invoke r.fr_inst = SOME (nm,rops) /\ LENGTH rops = LENGTH ops /\
        eval_operands ops s = SOME args /\
        eval_operands rops r.fr_state = SOME rargs /\
        !k. k < LENGTH ops ==>
          op_taint r.fr_taint (EL k ops) = {} /\
          fmp_value_rel r.fr_sites (op_prov G (EL k ops)) {}
            (EL k args) (EL k rargs) /\
          (op_prov G (EL k ops) = NONE ==>
             op_prov r.fr_prov (EL k rops) = NONE) /\
          (!b z c id.
             op_prov G (EL k ops) = SOME (b,z) /\
             FLOOKUP r.fr_sites (b,z) = SOME (c,id) ==>
             op_prov r.fr_prov (EL k rops) = SOME (c,z))
End

(* The chain at a matched point of function g.  s is the level caller, reached
   in X for every gas filling under each row's record; vr is the level root and
   pfx the readings used before this point.  es and n are the level events and
   their count since the entry of g, rs0 and rt0 the entry readings of the
   level and of the target.  R p relates row p to row p + 1: the 14 band
   passes at 23 to 36, the hand-off at 37.  sm and fl are those of g's own
   entry clause. *)
Definition fold_chain_inv_def:
  fold_chain_inv del form R D X vr eom sm fl PG stk pfx G g ei s
                 rs0 rt0 es n rows <=>
    active_inst g ei s /\
    vr.vs_gas_readings = pfx ++ s.vs_gas_readings /\
    s.vs_gas_readings = DROP n rs0 /\
    (rows 38).fr_state.vs_gas_readings =
      DROP (LENGTH (FILTER (\e. ~del e) es)) rt0 /\
    (!q. 23 <= q /\ q <= 38 ==>
       active_inst (form q g) (rows q).fr_inst (rows q).fr_state /\
       (!gs. ?stk_gs.
          stack_gas_variant stk stk_gs /\
          frame_reachable F (vr with vs_gas_readings := pfx ++ gs) X stk_gs
            PG G (rows q).fr_taint g ei (s with vs_gas_readings := gs)) /\
       fold_row_tie D (fmp_memory_ceiling eom fl) G ei s (rows q)) /\
    (!q. 23 <= q /\ q <= 37 ==> fold_call_words G ei s (rows q)) /\
    (!p. 23 <= p /\ p <= 37 ==> R p (rows p) (rows (p + 1))) /\
    fmp_ld_sites sm SUBMAP fmp_ld_sites (rows 38).fr_sites
End

(* The return case.  The readings line is the entry clause's own count line at
   the returning level run.  STOPPED on the last hypothesis: no field of the
   invariant gives it. *)
Theorem fold_chain_ret:
  fold_chain_inv del form R D X vr eom sm fl PG stk pfx G g ri s
                 rs0 rt0 es n rows /\
  ri.inst_opcode = RET /\ step_inst k X ri s = IntRet ir se /\
  DROP n rs0 = DROP (LENGTH (FILTER (\e. ~del e) es)) rt0 /\
  (!i. i IN (rows 38).fr_placed /\ i < fmp_memory_ceiling eom fl ==>
       i IN (rows 38).fr_taint.t_mem) ==>
  ?jr te.
    step_inst k X' (rows 38).fr_inst (rows 38).fr_state = IntRet jr te /\
    fmp_stretch_res D X vr eom sm fl stk g (IntRet ir se) (IntRet jr te)
Proof
  cheat
QED

(* The level call: any argument words and any caller state give the callee
   entry.  The function's shape alone supplies both conditions, a first block
   and no PHI in it. *)
Theorem fold_level_call_entry:
  wf_function callee /\ first_block_no_phi callee ==>
  ?cs i.
    setup_callee callee args s = SOME cs /\
    enters_block callee cs cs /\ active_inst callee i cs
Proof
  cheat
QED

val () = app (fn (name, th) =>
    print ("HEADER " ^ name ^ "\n" ^ term_to_string (concl th) ^ "\n"))
  [("fold_row_tie_def", fold_row_tie_def),
   ("fold_call_words_def", fold_call_words_def),
   ("fold_chain_inv_def", fold_chain_inv_def),
   ("fold_chain_ret", fold_chain_ret),
   ("fold_level_call_entry", fold_level_call_entry)];
