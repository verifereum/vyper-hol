Theory o2RunStackEvents
Ancestors
  gasEvents gasEventsFuel venomExecSemantics venomState venomInst
  ptrDiscipline contextCodegenRel list rich_list arithmetic
  venomExecProofs venomInstProofs lowerDloadPtrRawReachable
  ptrSafeRun opcodeClass

Definition frame_events_rest_def:
  frame_events_rest fuel C fn s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => []
    | SOME bb =>
        gas_events_block fuel C fn.fn_name bb s ++
        (case exec_block fuel C bb s of
           OK s' => if s'.vs_halted then [] else gas_events_blocks fuel C fn s'
         | _ => [])
End

Definition frame_return_def:
  frame_return fuel C fn s =
    case lookup_block s.vs_current_bb fn.fn_blocks of
      NONE => NONE
    | SOME bb =>
        case exec_block fuel C bb s of
          IntRet ret e => SOME (ret, e)
        | OK s' =>
            if s'.vs_halted then NONE
            else (case run_blocks fuel C fn s' of
                    IntRet ret e => SOME (ret, e)
                  | _ => NONE)
        | _ => NONE
End

Theorem frame_entered_events_return:
  enters_block fn s t ==>
  frame_events_rest fuel C fn t = gas_events_blocks (SUC fuel) C fn s /\
  frame_return fuel C fn t =
    (case run_blocks (SUC fuel) C fn s of
       IntRet ret e => SOME (ret,e) | _ => NONE)
Proof
  strip_tac >> fs[enters_block_def] >>
  drule eval_phis_preserves_current_bb >> strip_tac >> gvs[] >>
  conj_tac
  >- (CONV_TAC (RAND_CONV (REWR_CONV gas_events_blocks_def)) >>
      simp[frame_events_rest_def]) >>
  CONV_TAC (RAND_CONV (ONCE_DEPTH_CONV (REWR_CONV run_blocks_def))) >>
  simp[frame_return_def] >>
  Cases_on `exec_block fuel C bb (s_phi with vs_inst_idx :=
                    phi_prefix_length bb.bb_instructions)` >> gvs[] >>
  rename1 `exec_block _ _ _ _ = OK u` >>
  Cases_on `u.vs_halted` >> simp[]
QED
