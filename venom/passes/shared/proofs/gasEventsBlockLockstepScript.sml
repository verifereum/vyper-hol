(* Equal reached GAS events of two functions run block by block at the same
   fuel, from a per-block lift over an abstract state relation. *)
Theory gasEventsBlockLockstep
Ancestors gasEvents venomExecSemantics venomState venomInst list

Theorem gas_events_blocks_run_block:
  gas_events_blocks (SUC n) X f s =
  case lookup_block s.vs_current_bb f.fn_blocks of
    NONE => []
  | SOME bb =>
      (case eval_phis s bb.bb_instructions of
         OK p => gas_events_block n X f.fn_name bb
                   (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
       | _ => []) ++
      (case run_block n X bb s of
         OK u => if u.vs_halted then [] else gas_events_blocks n X f u
       | _ => [])
Proof
  CONV_TAC (LHS_CONV (REWR_CONV gas_events_blocks_def)) >>
  Cases_on `lookup_block s.vs_current_bb f.fn_blocks` >> simp[] >>
  qspec_then `s` (qspec_then `x.bb_instructions` strip_assume_tac)
    eval_phis_ok_or_error_defs >> simp[run_block_def]
QED

Theorem gas_events_blocks_block_lockstep_guarded:
  f'.fn_name = f.fn_name /\
  (!n d s t. R s t /\ A (SUC n) d s ==>
     (lookup_block s.vs_current_bb f.fn_blocks = NONE /\
      lookup_block t.vs_current_bb f'.fn_blocks = NONE) \/
     ?bb bb'.
       lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       lookup_block t.vs_current_bb f'.fn_blocks = SOME bb' /\
       (case eval_phis t bb'.bb_instructions of
          OK p => gas_events_block n X' f.fn_name bb'
                    (p with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
        | _ => []) =
       (case eval_phis s bb.bb_instructions of
          OK p => gas_events_block n X f.fn_name bb
                    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
        | _ => []) /\
       ((?s' t'. run_block n X bb s = OK s' /\ run_block n X' bb' t = OK t' /\
                 (s'.vs_halted <=> t'.vs_halted) /\ (~s'.vs_halted ==> R s' t' /\ A n (SUC d) s')) \/
        ((!s'. run_block n X bb s <> OK s') /\
         (!t'. run_block n X' bb' t <> OK t')))) ==>
  !n d s t. R s t /\ A n d s ==> gas_events_blocks n X' f' t = gas_events_blocks n X f s
Proof
  strip_tac >> Induct
  >- simp[gas_events_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n d s t. R s t /\ A (SUC n) d s ==> _` (qspecl_then [`n`, `d`, `s`, `t`] mp_tac) >>
  simp[] >> strip_tac >>
  simp[gas_events_blocks_run_block] >>
  Cases_on `run_block n X bb s` >> Cases_on `run_block n X' bb' t` >>
  gvs[] >> metis_tac[]
QED

Theorem gas_events_blocks_block_lockstep:
  f'.fn_name = f.fn_name /\
  (!n s t. R s t ==>
     (lookup_block s.vs_current_bb f.fn_blocks = NONE /\
      lookup_block t.vs_current_bb f'.fn_blocks = NONE) \/
     ?bb bb'.
       lookup_block s.vs_current_bb f.fn_blocks = SOME bb /\
       lookup_block t.vs_current_bb f'.fn_blocks = SOME bb' /\
       (case eval_phis t bb'.bb_instructions of
          OK p => gas_events_block n X' f.fn_name bb'
                    (p with vs_inst_idx := phi_prefix_length bb'.bb_instructions)
        | _ => []) =
       (case eval_phis s bb.bb_instructions of
          OK p => gas_events_block n X f.fn_name bb
                    (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
        | _ => []) /\
       ((?s' t'. run_block n X bb s = OK s' /\ run_block n X' bb' t = OK t' /\
                 (s'.vs_halted <=> t'.vs_halted) /\ (~s'.vs_halted ==> R s' t')) \/
        ((!s'. run_block n X bb s <> OK s') /\
         (!t'. run_block n X' bb' t <> OK t')))) ==>
  !n s t. R s t ==> gas_events_blocks n X' f' t = gas_events_blocks n X f s
Proof
  strip_tac >>
  mp_tac (Q.INST [`A` |-> `\n:num d:num s:venom_state. T`]
    gas_events_blocks_block_lockstep_guarded) >>
  simp[] >> metis_tac[]
QED
