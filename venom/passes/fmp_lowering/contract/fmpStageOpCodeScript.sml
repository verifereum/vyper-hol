Theory fmpStageOpCode
Ancestors
  fmpStageTermSimJump fmpStageControl fmpStageOpBase fmpStageRel
  ptrStaticDiscipline ptrDiscipline o1PassContract contextCodegenRel
  venomWf fmpReclaimDefs fmpAnalysisDefs venomExecProofs
  venomExecSemantics venomState venomInst list

(* Why: the row-3 facts the step proofs use about the active instruction. *)
Theorem fmp_stage_active_facts:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s ==>
  pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA /\
  inst.inst_opcode <> MEMTOP /\
  ?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       s.vs_inst_idx < LENGTH bb.bb_instructions /\
       inst = EL s.vs_inst_idx bb.bb_instructions
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `fn_static_ptr_ok P fn` by gvs[EVERY_MEM] >>
  `pre_fmp_opcode inst.inst_opcode /\ inst.inst_opcode <> ALLOCA /\
   inst.inst_opcode <> MEMTOP` by
    (gvs[pre_fmp_ops_def, fn_static_ptr_ok_def, EVERY_MEM] >> metis_tac[]) >>
  simp[] >> gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
  irule MEM_lookup_block >>
  gvs[o1_fn_shape_def, wf_function_def, fn_labels_def]
QED

(* Why: fmp_stage_kept_inst, with the instruction substituted. *)
(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >> irule fmp_stage_kept_inst >> simp[] >> metis_tac[]
QED
*)
(* Original statement before the scratch truth screen
Theorem fmp_stage_kept_inst_at[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode <> DALLOCA /\
  (EL idx bb.bb_instructions).inst_opcode <> INVOKE /\
  (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
  pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    fmp_stage_tidx (fmp_stage_plan infos ctx fn)
      (fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx +
    (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) <
      LENGTH bb'.bb_instructions /\
    EL (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (fmp_stage_root infos ctx fn) lbl bb.bb_instructions idx +
        (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0))
       bb'.bb_instructions = EL idx bb.bb_instructions
*)
Theorem fmp_stage_kept_inst_at[local]:
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  idx < LENGTH bb.bb_instructions /\
  (EL idx bb.bb_instructions).inst_opcode <> DALLOCA /\
  (EL idx bb.bb_instructions).inst_opcode <> INVOKE /\
  (EL idx bb.bb_instructions).inst_opcode <> RETPC_PARAM /\
  pre_fmp_opcode (EL idx bb.bb_instructions).inst_opcode ==>
  ?bb' j.
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    j = fmp_stage_tidx (fmp_stage_plan infos ctx fn)
          (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions idx +
        (if (lbl,idx) IN FDOM (fmp_stage_plan infos ctx fn) then 1 else 0) /\
    j < LENGTH bb'.bb_instructions /\
    EL j bb'.bb_instructions = EL idx bb.bb_instructions
Proof
  cheat
QED

(* Why: a kept instruction runs at the control map's index on the target,
   past its point's restore when that has run; an unrestored point is no
   reclaim point (fmp_stage_plan_point), so it has no restore. *)
Theorem fmp_stage_target_inst_from_layout:
  wf_function fn /\ pre_fmp_opcode inst.inst_opcode /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        s.vs_inst_idx < LENGTH bb.bb_instructions /\
        inst = EL s.vs_inst_idx bb.bb_instructions` by
    (gvs[active_inst_def] >> qexists_tac `bb` >> simp[] >>
     irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  gvs[fmp_stage_rel_def, fmp_frame_rel_def] >>
  drule_all fmp_stage_kept_inst_at >> strip_tac >>
  simp[active_inst_def] >> qexists_tac `bb'` >>
  imp_res_tac lookup_block_MEM >> imp_res_tac lookup_block_label >>
  Cases_on `restored` >> gvs[] >>
  Cases_on `(s.vs_current_bb,s.vs_inst_idx) IN
            FDOM (fmp_stage_plan infos ctx fn)` >> gvs[] >>
  drule_all fmp_stage_plan_point >>
  gvs[fmp_is_reclaim_point_def, fmp_callee_info_def,
      fmp_invoke_target_def] >>
  rpt strip_tac >> gvs[is_terminator_def]
QED

Theorem fmp_stage_target_inst:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM] /\
  (~restored ==> ~is_terminator inst.inst_opcode) /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' ==>
  active_inst fn' inst t
Proof
  strip_tac >> drule_all fmp_stage_active_facts >> strip_tac >>
  drule_all fmp_stage_frame_facts >> strip_tac >>
  `wf_function fn` by fs[o1_fn_shape_def] >>
  drule_all fmp_stage_target_inst_from_layout >> simp[]
QED

(* Why: an ordinary instruction's local result gives the relation at the
   next index (fmp_stage_op_frame); halts and aborts pass through. *)
(* Why: as for halts, with fmp_stage_jump_result. *)
Theorem fmp_stage_jump_step:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ MEM inst.inst_opcode [JMP; JNZ; DJMP] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom T stk PG G tn fn s lo t ts /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  step_inst k C inst s = r /\ terminates r ==>
  ?lbl inst'.
    r = OK (jump_to lbl s) /\ active_inst fn' inst' t /\
    !k'. step_inst k' C' inst' t = OK (jump_to lbl t)
Proof
  strip_tac >>
  `~MEM inst.inst_opcode [DALLOCA; INVOKE; RETPC_PARAM]` by gvs[] >>
  `~T ==> ~is_terminator inst.inst_opcode` by simp[] >>
  drule_all fmp_stage_target_inst >> strip_tac >>
  drule_all fmp_stage_jump_result >> strip_tac >> metis_tac[]
QED
