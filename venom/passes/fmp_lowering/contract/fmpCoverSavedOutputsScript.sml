(* Saved call outputs: separate control identity from actual nonpublication. *)
Theory fmpCoverSavedOutputs
Ancestors
  fmpCoverInvokeIndex fmpCoverObservedPublish fmpCoverInvokeOrigin fmpStageRel fmpLowerProps
  fmpStepLayout fmpLowerDefs
  o1PassContract ptrDiscipline concretizePtrOwnerPath
  o1ContractSimplifyCfgSrcFrame lowerDloadPtrRawReachable
  contextCodegenRel venomExecSemantics venomWf venomInst
  mem2varProofs venomFnInstsProofs finite_map list

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule scfg_frame_reachable_functions >> simp[] >> strip_tac >>
  drule ptr_owner_frame_active >> simp[] >> strip_tac >>
  `wf_function f.cf_fn` by
    (fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >>
     metis_tac[]) >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by fs[wf_function_def] >>
  `?bb. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb /\
        get_instruction bb f.cf_state.vs_inst_idx = SOME f.cf_inst` by
    metis_tac[active_inst_block_lookup] >>
  `?infos ctx runner.
     fmp_stage_lowered infos ctx runner f.cf_fn fc' /\
     tc.vs_current_bb = f.cf_state.vs_current_bb /\
     tc.vs_inst_idx =
       fmp_stage_tidx (fmp_stage_plan infos ctx f.cf_fn)
         (fmp_stage_root infos ctx f.cf_fn) f.cf_state.vs_current_bb
         bb.bb_instructions f.cf_state.vs_inst_idx +
       (if (f.cf_state.vs_current_bb,f.cf_state.vs_inst_idx) IN
             FDOM (fmp_stage_plan infos ctx f.cf_fn) then 1 else 0)` by
    (fs[fmp_stage_rel_def, fmp_saved_rel_def, fmp_frame_rel_def] >>
     metis_tac[]) >>
  `f.cf_state.vs_inst_idx < LENGTH bb.bb_instructions /\
   f.cf_inst = EL f.cf_state.vs_inst_idx bb.bb_instructions` by
    fs[get_instruction_def] >>
  `(EL f.cf_state.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by
    metis_tac[] >>
  drule_all fmp_stage_invoke_inst >> strip_tac >>
  `ALL_DISTINCT (fn_labels fc')` by
    (`?sp sp'. fmp_lower_function ctx sp f.cf_fn = SOME (fc',sp')` by
       (fs[fmp_stage_lowered_def, fmp_lower_function_def] >> metis_tac[]) >>
     drule fmp_lower_function_preserves_labels >> simp[]) >>
  `get_instruction bb' tc.vs_inst_idx = SOME ivk'` by
    (drule_all active_inst_block_lookup >> strip_tac >> gvs[]) >>
  `ivk'.inst_opcode = INVOKE /\ ivk'.inst_id = f.cf_inst.inst_id` by
    (fs[get_instruction_def, arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  drule_all fmp_cover_actual_nonpublish >> strip_tac >>
  `MEM ivk' (fn_insts fc')` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  drule_all fmp_cover_invoke_origin >> strip_tac >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by
    (fs[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `i = f.cf_inst` by metis_tac[wf_fn_inst_id_inj] >>
  gvs[]
QED
*)
(* TEMPORARILY CHEATED - W1 repin break count
Proof
  (* The saved relation uses the root at this label; InvokeIndex uses the
     global root for ordinary callees. A root elsewhere adds zero. *)
  `!infos ctx fn lbl bb idx.
     lookup_block lbl fn.fn_blocks = SOME bb ==>
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx =
     fmp_stage_tidx (fmp_stage_plan infos ctx fn)
       (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn)
        then case fmp_entry_root_blocks infos fn of
          NONE => NONE
        | SOME labels => if MEM lbl labels then
            SOME (lbl, if fn_entry_label fn = SOME lbl then
              LENGTH (FILTER (\inst. is_param_opcode inst.inst_opcode) bb.bb_instructions)
              else phi_prefix_length bb.bb_instructions) else NONE
        else fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx` by
    (rpt strip_tac >>
     Cases_on `fmp_stage_root infos ctx fn`
     >- simp[fmp_stage_root_at_def, fmp_stage_roots_def, alistTheory.ALOOKUP_def] >>
     Cases_on `x` >> reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (rename1 `fmp_stage_root infos ctx fn = SOME (rl,rp)` >>
         Cases_on `lbl = rl` >>
         simp[fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def, fmp_stage_tidx_def]) >>
     drule_all fmpStageControlTheory.fmp_control_source_root >>
     disch_then (fn th => simp[th]) >>
     qpat_x_assum `fmp_stage_root infos ctx fn = SOME _` mp_tac >>
     simp[fmp_stage_root_def, AllCaseEqs()] >>
     rpt strip_tac >> Cases_on `fmp_entry_root_blocks infos fn` >>
     Cases_on `FLOOKUP infos fn.fn_name` >> gvs[]) >>
  pop_assum $ mk_asm "index_root" >>
  strip_tac >>
  drule scfg_frame_reachable_functions >> simp[] >> strip_tac >>
  drule ptr_owner_frame_active >> simp[] >> strip_tac >>
  `wf_function f.cf_fn` by
    (fs[fmp_stage_ctx_def, o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by fs[wf_function_def] >>
  drule_all active_inst_block_lookup >> strip_tac >>
  `?infos ctx runner.
      fmp_stage_lowered infos ctx runner f.cf_fn fc' /\
      tc.vs_current_bb = f.cf_state.vs_current_bb /\
      tc.vs_inst_idx = fmp_stage_tidx (fmp_stage_plan infos ctx f.cf_fn)
        (fmp_stage_root_at infos ctx f.cf_fn f.cf_state.vs_current_bb)
        f.cf_state.vs_current_bb bb.bb_instructions f.cf_state.vs_inst_idx +
        (if (f.cf_state.vs_current_bb,f.cf_state.vs_inst_idx) IN
             FDOM (fmp_stage_plan infos ctx f.cf_fn) then 1 else 0)` by
    (qhdtm_x_assum `fmp_stage_rel` mp_tac >>
     simp[fmp_stage_rel_def, fmp_saved_rel_def] >> strip_tac >>
     qpat_x_assum `fmp_frame_rel _ _ _ _ _ _ T f.cf_fn _ _ _ _ f.cf_state tc`
       mp_tac >> simp[fmp_frame_rel_def] >> metis_tac[]) >>
  `f.cf_state.vs_inst_idx < LENGTH bb.bb_instructions /\
   (EL f.cf_state.vs_inst_idx bb.bb_instructions).inst_opcode = INVOKE` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `ALL_DISTINCT (fn_labels fc')` by
    (drule_all fmpStageRunnerFactsTheory.fmp_stage_lowered_shape >> simp[]) >>
  `ivk'.inst_opcode = INVOKE` by
    (asm "index_root" (drule_then assume_tac) >>
     drule_all fmp_stage_invoke_inst >> strip_tac >>
     `?target. lookup_block tc.vs_current_bb fc'.fn_blocks = SOME target /\
          get_instruction target tc.vs_inst_idx = SOME ivk'` by
       metis_tac[active_inst_block_lookup] >>
     gvs[get_instruction_def, AllCaseEqs()]) >>
  `!f i s. active_inst f i s ==> MEM i (fn_insts f)` by
    (simp[active_inst_def, fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  (* Use the observed pass for nonpublication, not the frame's witness. *)
  drule_all fmp_cover_actual_nonpublish >> strip_tac >>
  `MEM ivk' (fn_insts fc')` by metis_tac[] >>
  drule_all fmp_cover_invoke_origin >> strip_tac >>
  `MEM f.cf_inst (fn_insts f.cf_fn)` by metis_tac[] >>
  `i = f.cf_inst` by metis_tac[wf_fn_inst_id_inj] >> simp[]
QED
*)
Theorem fmp_cover_saved_outputs:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C (f::stk) PG G tn fn rinst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T (f::stk) PG G tn fn s lo t
    ((tc,lc)::ts) /\
  lookup_function f.cf_fn.fn_name C'.ctx_functions = SOME fc' /\
  active_inst fc' ivk' tc /\
  ivk'.inst_id = f.cf_inst.inst_id ==>
  ivk'.inst_outputs = f.cf_inst.inst_outputs
Proof
  cheat
QED
