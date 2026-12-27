(* Scratch statement: at a certificate whose run exits, the marks are no more
   than the lowered unit's GAS events at one fuel. *)
Theory o2ExitMarksBoundScratch
Ancestors
  linkedRuntimeFuel fragGasOrigin gasExplicitSites gasEvents gasEventsFuel
  fragExec linkedRawUnitShape compileUnit venomExecSemantics venomInst
  venomState list

Theorem lower_vyper_runtime_unit_exit_marks_bounded_mods:
  lower_vyper_runtime_unit_mods mods exps rpolicy = SOME unit ==>
  ?fuel. !shadow_ctx func vs marks r.
    unit.cu_context.ctx_entry = SOME "__entry" /\
    lookup_function "__entry" unit.cu_context.ctx_functions = SOME func /\
    fn_entry_label func = SOME "__entry" /\
    exit_result r /\
    gas_origin_path T (gas_explicit_sites unit.cu_context shadow_ctx)
      unit.cu_context func
      (vs with <| vs_prev_bb := NONE; vs_current_bb := "__entry";
                  vs_inst_idx := 0 |>) marks r ==>
    LENGTH marks <=
      LENGTH (gas_events_blocks fuel unit.cu_context func
        (vs with <| vs_prev_bb := NONE; vs_current_bb := "__entry";
                    vs_inst_idx := 0 |>))
Proof
  cheat
QED
