Theory functionInlinerRestoreLive
Ancestors
  o2FunctionInlinerContract
  paramLayout functionInlinerSiteRun functionInlinerSiteStep functionInlinerSiteLayout
  functionInlinerSiteRel functionInlinerContract functionInlinerRestoreDiscipline
  extendRestoreGeometry loweringCallBudgetHistory o1LowerDloadOccurrence
  ptrDiscipline contextCodegenRel venomExecSemantics venomState venomInst
  venomLayout venomExecProofs venomWf basePtrProofs o1FrameLockstep
  analysisSimProofsBase arithmetic rich_list
  o1LowerDloadClosure pointerConfinedProps pointerConfinedDefs unitShapeDefs
  lowerDloadPtrOrdinary o1LowerDloadAddressArithmetic blockPrefixEquiv
  finite_map pred_set relation list words

Definition inl_restore_live_cut_def:
  inl_restore_live_cut C C' site fs bb k f a i <=>
    MEM f.if_fn (reachable_ctx C).ctx_functions /\
    MEM a.ia_fn C'.ctx_functions /\
    lookup_block f.if_state.vs_current_bb f.if_fn.fn_blocks = SOME bb /\
    f.if_state.vs_inst_idx = k /\ get_instruction bb k = SOME i /\
    active_inst a.ia_fn a.ia_inst a.ia_state /\
    inl_site_frame_position site f fs a
End

Definition inl_restore_live_affine_def:
  inl_restore_live_affine f t i <=>
    !l r. MEM i.inst_opcode [ADD; SUB] /\ i.inst_operands = [l;r] /\
          first_prov f.if_prov [l;r] <> NONE /\
          first_prov f.if_occ [l;r] = NONE ==>
      (op_prov f.if_prov r = NONE /\
       eval_operand r f.if_state = eval_operand (inl_map_operand f.if_var r) t) \/
      (i.inst_opcode = ADD /\ op_prov f.if_prov l = NONE /\
       eval_operand l f.if_state = eval_operand (inl_map_operand f.if_var l) t)
End

Definition inl_restore_live_step_def:
  inl_restore_live_step C C' site PG HP opening a mids closing r fs
    (f,t) (g,u) <=>
    ?bb k i act sp tp.
      inl_restore_live_cut C C' site fs bb k f act i /\ act.ia_state = t /\
      inl_restore_inside opening a mids closing r bb k /\
      i.inst_opcode = act.ia_inst.inst_opcode /\
      ~MEM i.inst_opcode [INVOKE; DALLOCA; SETFMP] /\
      inl_effect_outputs f fs i act.ia_inst /\
      step_inst_base i f.if_state = OK sp /\ step_inst_base act.ia_inst t = OK tp /\
      if is_terminator i.inst_opcode then
        ?dst sn.
          MEM i.inst_opcode [JMP; JNZ; DJMP] /\
          ~sp.vs_halted /\ ~tp.vs_halted /\
          opening <> closing /\ (MEM dst mids \/ dst = closing) /\
          lookup_block sp.vs_current_bb f.if_fn.fn_blocks = SOME dst /\
          enters_block f.if_fn sp sn /\ enters_block act.ia_fn tp u /\
          g = f with <|if_state := sn;
              if_prov := entry_prov f.if_fn sp f.if_prov;
              if_occ := entry_prov f.if_fn sp f.if_occ;
              if_tvar := (entry_taint_vars f.if_fn sp
                (entry_taint with t_var := f.if_tvar)).t_var|> /\
          inl_site_frame_position site g fs (act with ia_state := u)
      else
        (MEM i.inst_opcode [ASSIGN; ADD; SUB] ==>
           inl_operands_mapped f.if_var i act.ia_inst) /\
        inl_restore_live_affine f t i /\
        g = f with <|if_state := next_inst sp;
            if_prov := step_prov PG f.if_prov i sp;
            if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
            if_tvar := (step_taint i f.if_state sp
              (entry_taint with t_var := f.if_tvar)).t_var|> /\
        u = next_inst tp
End

Definition inl_restore_live_execution_def:
  inl_restore_live_execution C C' site PG HP opening a mids closing r fs
    (f0,t0,saved) (f,t,dyn) <=>
    ?i act op rop sz v sp tp g endi finish.
      inl_restore_live_cut C C' site fs opening a f0 act i /\
      act.ia_state = t0 /\
      i.inst_opcode = DALLOCA /\ i.inst_operands = [op] /\ i.inst_outputs = [v] /\
      act.ia_inst.inst_opcode = DALLOCA /\ act.ia_inst.inst_operands = [rop] /\
      inl_effect_outputs f0 fs i act.ia_inst /\
      eval_operand op f0.if_state = SOME sz /\ eval_operand rop t0 = SOME sz /\
      step_inst_base i f0.if_state = OK sp /\ step_inst_base act.ia_inst t0 = OK tp /\
      (if ceil32 (w2n sz) = 0 then dyn = saved
       else
         FLOOKUP saved (w2n f0.if_state.vs_fmp,ceil32 (w2n sz)) = NONE /\
         dyn = saved |+ ((w2n f0.if_state.vs_fmp,ceil32 (w2n sz)),w2n t0.vs_fmp)) /\
      g = f0 with <|if_state := next_inst sp;
          if_prov := step_prov PG f0.if_prov i sp;
          if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
          if_tvar := (step_taint i f0.if_state sp
            (entry_taint with t_var := f0.if_tvar)).t_var|> /\
      RTC (inl_restore_live_step C C' site PG HP opening a mids closing r fs)
        (g,next_inst tp) (f,t) /\
      inl_restore_live_cut C C' site fs closing r f finish endi /\
      finish.ia_state = t /\ finish.ia_fn = act.ia_fn
End

Triviality inl_restore_saved_binding:
  inl_vars_agree sites saved f t /\ saved SUBMAP dyn /\
  ~retpc_var f.if_fn v /\ lookup_var v f.if_state = SOME x /\
  FLOOKUP f.if_occ v = NONE /\ FLOOKUP f.if_prov v = SOME (b,z) ==>
  if z = 0 then
    ?d. d <= w2n t.vs_fmp /\ lookup_var (f.if_var v) t = SOME (x + n2w d - n2w b)
  else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
Proof
  simp[inl_vars_agree_def] >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  Cases_on `z = 0` >> gvs[inl_value_agree_bounded_def, inl_value_agree_def] >>
  metis_tac[SUBMAP_FLOOKUP_EQN]
QED

Theorem inl_restore_target_unwritten:
  inl_effect_outputs f fs i j /\
  step_inst_base j t = OK tp /\ j.inst_opcode <> INVOKE ==>
  (!v. ~MEM v i.inst_outputs ==>
       lookup_var (f.if_var v) tp = lookup_var (f.if_var v) t) /\
  (!g v x. MEM g fs /\ lookup_var v g.if_state = SOME x ==>
       lookup_var (g.if_var v) tp = lookup_var (g.if_var v) t)
Proof
  strip_tac >>
  `step_inst 0 C j t = OK tp` by simp[step_inst_non_invoke] >>
  fs[inl_effect_outputs_def, INJ_DEF, lookup_var_def] >>
  rpt strip_tac >>
  irule (REWRITE_RULE [lookup_var_def] step_inst_preserves_lookup) >>
  qexistsl_tac [`C`, `0`, `j`] >>
  simp[MEM_MAP] >> rpt strip_tac >> gvs[] >>
  fs[]
  >- metis_tac[] >>
  fs[flookup_thm] >> metis_tac[]
QED

Triviality inl_restore_suspended_target:
  EVERY (\g. inl_scratch_live_values {} (saved : (num # num) |-> num) dyn g t (c : bytes32)) fs /\
  (!g v x. MEM g fs /\ lookup_var v g.if_state = SOME x ==>
     lookup_var (g.if_var v) u = lookup_var (g.if_var v) t) ==>
  EVERY (\g. inl_scratch_live_values {} saved dyn g u c) fs
Proof
  simp[EVERY_MEM, inl_scratch_live_values_def] >> rpt strip_tac >>
  first_x_assum (drule_all_then SUBST1_TAC) >> metis_tac[]
QED

Triviality inl_restore_open_live:
  inl_R lo D tn sites saved ids (f::fs) t /\
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\
  j.inst_opcode = DALLOCA /\
  inl_effect_outputs f fs i j /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  saved SUBMAP dyn /\ v IN discarded ==>
  inl_scratch_live_values discarded saved dyn
    (f with <|if_state := next_inst sp;
       if_prov := step_prov PG f.if_prov i sp;
       if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
       if_tvar := q|>) (next_inst tp) t.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g (next_inst tp) t.vs_fmp) fs
Proof
  strip_tac >>
  `step_inst 0 C i f.if_state = OK sp` by simp[step_inst_non_invoke] >>
  `j.inst_opcode <> INVOKE` by simp[] >>
  drule_all inl_restore_target_unwritten >> strip_tac >>
  `inl_vars_agree sites saved f t /\
    (!g. MEM g fs ==> inl_vars_agree sites saved g t)` by
    fs[inl_R_def, LET_THM, EVERY_MEM] >>
  qpat_x_assum `inl_R _ _ _ _ _ _ _ _` kall_tac >>
  conj_tac
  >- (simp[inl_scratch_live_values_def, next_inst_def, lookup_var_set_inst_idx, step_prov_def,
           occurrence_step_def, FLOOKUP_set_prov] >>
      rpt strip_tac >> rename1 `u NOTIN discarded` >>
      `u <> v` by metis_tac[] >>
      `lookup_var u sp = lookup_var u f.if_state`
        by metis_tac[step_inst_preserves_lookup, MEM] >>
      gvs[] >>
      `lookup_var (f.if_var u) tp = lookup_var (f.if_var u) t` by metis_tac[MEM] >>
      drule_all_then mp_tac inl_restore_saved_binding >> simp[]) >>
  irule inl_restore_suspended_target >>
  qexists_tac `t` >> simp[next_inst_def, lookup_var_set_inst_idx] >>
  simp[EVERY_MEM, inl_scratch_live_values_def] >> rpt strip_tac >>
  `inl_vars_agree sites saved g t` by metis_tac[] >>
  drule_all_then mp_tac inl_restore_saved_binding >> simp[]
QED

Triviality inl_restore_inside_no_param:
  param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  inl_restore_inside opening a mids closing r bb k /\
  get_instruction bb k = SOME i ==>
  i.inst_opcode <> PARAM
Proof
  strip_tac >> drule_all inl_restore_window_interior_ordinary >> strip_tac >>
  qpat_x_assum `get_instruction _ _ = _` mp_tac >>
  simp[get_instruction_def, AllCaseEqs()] >> strip_tac >>
  `MEM i (inl_restore_interior opening a mids closing r)` by
    (Cases_on `opening = closing` >>
     fs[inl_restore_inside_def, inl_restore_interior_def, MEM_APPEND,
        MEM_FLAT, MEM_MAP, PULL_EXISTS]
     >- (gvs[] >> simp[MEM_EL, LENGTH_TAKE_EQ] >>
         qexists_tac `k - SUC a` >>
         `k - SUC a + SUC a = k` by decide_tac >>
         `k - SUC a < LENGTH (DROP (SUC a) bb.bb_instructions) /\
          k - SUC a < r - SUC a` by (simp[LENGTH_DROP] >> decide_tac) >>
         simp[EL_TAKE, EL_DROP] >> decide_tac) >>
     gvs[]
     >- (disj1_tac >> disj1_tac >> simp[MEM_EL] >> qexists_tac `k - SUC a` >>
         simp[EL_DROP] >> decide_tac)
     >- metis_tac[EL_MEM]
     >> disj2_tac >> simp[MEM_EL, LENGTH_TAKE_EQ] >>
     qexists_tac `k` >> simp[EL_TAKE] >> decide_tac) >>
  fs[EVERY_MEM] >>
  first_x_assum (drule_then mp_tac) >> Cases_on `i.inst_opcode` >>
  simp[is_param_opcode_def]
QED

Theorem inl_restore_branch_source_phi:
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  opening <> closing /\ (MEM dst mids \/ dst = closing) ==>
  phi_prefix_length dst.bb_instructions = 0
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI)
      (FLAT (MAP (\bb. bb.bb_instructions) mids) ++ TAKE r closing.bb_instructions) /\
    r < LENGTH closing.bb_instructions /\ (EL r closing.bb_instructions).inst_opcode = SETFMP` by
    (gvs[extend_restore_ok_def, LET_THM, EVERY_MEM] >> metis_tac[]) >>
  gvs[EVERY_FLAT, EVERY_MAP, EVERY_MEM]
  >- (irule no_phis_phi_prefix_length_zero >> fs[EVERY_MEM] >> metis_tac[]) >>
  Cases_on `closing.bb_instructions` >> gvs[phi_prefix_length_def] >>
  Cases_on `r` >> gvs[] >>
  first_x_assum (qspec_then `h:instruction` mp_tac) >> simp[]
QED

Triviality inl_restore_live_branch:
  inl_scratch_live_values removed (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t c) fs /\
  phi_prefix_length dst.bb_instructions = 0 /\
  lookup_block sp.vs_current_bb f.if_fn.fn_blocks = SOME dst /\
  enters_block f.if_fn sp sn /\ enters_block act.ia_fn tp u /\
  inl_site_frame_position site
    (f with <|if_state := sn;
         if_prov := entry_prov f.if_fn sp f.if_prov;
         if_occ := entry_prov f.if_fn sp f.if_occ; if_tvar := q|>)
    fs (act with ia_state := u) /\
  is_terminator i.inst_opcode /\ j.inst_opcode = i.inst_opcode /\
  i.inst_opcode <> INVOKE /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base j t = OK tp ==>
  inl_scratch_live_values removed saved dyn
    (f with <|if_state := sn;
         if_prov := entry_prov f.if_fn sp f.if_prov;
         if_occ := entry_prov f.if_fn sp f.if_occ; if_tvar := q|>) u c /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g u c) fs
Proof
  strip_tac >>
  `sn = sp with vs_inst_idx := 0` by
    (qpat_x_assum `enters_block f.if_fn sp sn` mp_tac >>
     simp[enters_block_def, phi_prefix_length_zero_eval_phis_ok]) >>
  `u.vs_inst_idx = 0` by
    (Cases_on `fs` >>
     gvs[inl_site_frame_position_def, inl_clone_pc_def, inl_caller_pc_def, LET_THM] >>
     Cases_on `f.if_fn = site.site_caller` >> gvs[]) >>
  `u.vs_vars = tp.vs_vars` by
    (qpat_x_assum `enters_block act.ia_fn tp u` mp_tac >>
     simp[enters_block_def, PULL_EXISTS] >> rpt strip_tac >>
     gvs[phi_prefix_length_zero_eval_phis_ok]) >>
  `!G. entry_prov f.if_fn sp G = G` by
    (simp[entry_prov_def] >> Cases_on `dst.bb_instructions` >>
     gvs[phi_prefix_length_def, phis_prov_def, AllCaseEqs()]) >>
  `step_inst 0 C i f.if_state = OK sp /\ step_inst 0 C' j t = OK tp` by
    simp[step_inst_non_invoke] >>
  drule_all step_terminator_preserves_vars >> strip_tac >>
  `!v. lookup_var v tp = lookup_var v t` by
    metis_tac[step_terminator_preserves_vars] >>
  fs[lookup_var_def, inl_scratch_live_values_def, EVERY_MEM]
QED

Triviality inl_restore_live_operand:
  opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  is_pointer_preserving_op i.inst_opcode /\ i.inst_opcode <> PHI /\
  MEM op i.inst_operands /\ (i.inst_opcode = ASSIGN ==> i.inst_operands = [op]) /\
  MEM v i.inst_outputs /\ ~retpc_var f.if_fn v /\
  v NOTIN pointer_derived_vars f.if_fn {root} /\
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  op_prov f.if_occ op = NONE /\ op_prov f.if_prov op = SOME (b,z) /\
  eval_operand op f.if_state = SOME x ==>
  if z = 0 then
    ?d. d <= w2n c /\ eval_operand (inl_map_operand f.if_var op) t =
      SOME (x + n2w d - n2w b)
  else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
Proof
  Cases_on `op` >> simp[op_prov_def, eval_operand_def, inl_map_operand_def] >>
  strip_tac >> rename1 `MEM (Var w) i.inst_operands` >>
  `w NOTIN pointer_derived_vars f.if_fn {root}` by
    metis_tac[pointer_derived_vars_forward, FINITE_SING] >>
  `~retpc_var f.if_fn w` by
    (Cases_on `i.inst_opcode = ASSIGN` >> fs[]
     >- metis_tac[retpc_assign_input_tracked] >>
     strip_tac >> drule_all opaque_use_ok_retpc_use >>
     qpat_x_assum `is_pointer_preserving_op _` mp_tac >>
     Cases_on `i.inst_opcode` >> gvs[is_pointer_preserving_op_def, retpc_use_ok_def]) >>
  fs[inl_scratch_live_values_def] >> metis_tac[]
QED

Triviality inl_restore_live_assign:
  opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  inl_operands_mapped f.if_var i j /\ inl_effect_outputs f fs i j /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  i.inst_outputs = [v] /\ ~retpc_var f.if_fn v /\
  v NOTIN pointer_derived_vars f.if_fn {root} /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,z) /\ lookup_var v sp = SOME x ==>
  if z = 0 then
    ?d. d <= w2n c /\ lookup_var (f.if_var v) tp = SOME (x + n2w d - n2w b)
  else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
Proof
  strip_tac >>
  `step_inst 0 C i f.if_state = OK sp /\ step_inst 0 C' j t = OK tp` by
    simp[step_inst_non_invoke] >>
  qpat_x_assum `step_inst 0 C i _ = _` mp_tac >>
  qpat_x_assum `step_inst 0 C' j _ = _` mp_tac >>
  simp[Once assign_step_success] >> strip_tac >>
  simp[Once assign_step_success] >> strip_tac >>
  gvs[inl_operands_mapped_def, inl_effect_outputs_def, occurrence_out_def, out_prov_def,
      first_prov_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE, AllCaseEqs()] >>
  rename1 `eval_operand arg f.if_state = SOME xv` >>
  mp_tac (Q.INST [`op` |-> `arg`, `x` |-> `xv`]
    (SPEC_ALL inl_restore_live_operand)) >>
  simp[is_pointer_preserving_op_def]
QED

Triviality inl_restore_live_binary_binding:
  opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  MEM i.inst_opcode [ADD; SUB] /\ i.inst_operands = [l;r] /\
  i.inst_outputs = [v] /\ ~retpc_var f.if_fn v /\
  v NOTIN pointer_derived_vars f.if_fn {root} /\
  first_prov f.if_occ [l;r] = NONE /\ first_prov f.if_prov [l;r] = SOME (b,z) /\
  eval_operand l f.if_state = SOME lx /\ eval_operand r f.if_state = SOME rx /\
  eval_operand (inl_map_operand f.if_var l) t = SOME ly /\
  eval_operand (inl_map_operand f.if_var r) t = SOME ry /\
  inl_restore_live_affine f t i ==>
  if z = 0 then
    ?d. d <= w2n c /\
      (if i.inst_opcode = ADD then ly + ry else ly - ry) =
      (if i.inst_opcode = ADD then lx + rx else lx - rx) + n2w d - n2w b
  else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `op_prov f.if_occ l = NONE /\ op_prov f.if_occ r = NONE` by
    (Cases_on `op_prov f.if_occ l` >> gvs[first_prov_def, AllCaseEqs()]) >>
  `(op_prov f.if_prov r = NONE /\ rx = ry) \/
    (i.inst_opcode = ADD /\ op_prov f.if_prov l = NONE /\ lx = ly)` by
    (qpat_x_assum `inl_restore_live_affine _ _ _`
       (mp_tac o Q.SPECL [`l`,`r`] o REWRITE_RULE [inl_restore_live_affine_def]) >>
     simp[]) >>
  pop_assum strip_assume_tac
  >- (`op_prov f.if_prov l = SOME (b,z)` by
        (Cases_on `op_prov f.if_prov l` >> gvs[first_prov_def, AllCaseEqs()]) >>
      mp_tac (Q.INST [`op` |-> `l`, `x` |-> `lx`] (SPEC_ALL inl_restore_live_operand)) >>
      Cases_on `i.inst_opcode = ADD` >> gvs[MEM, is_pointer_preserving_op_def] >>
      Cases_on `z = 0` >> gvs[] >> strip_tac >>
      qexists_tac `d` >> gvs[lower_dload_translate_add, lower_dload_translate_sub]) >>
  `op_prov f.if_prov r = SOME (b,z)` by fs[first_prov_def, AllCaseEqs()] >>
  mp_tac (Q.INST [`op` |-> `r`, `x` |-> `rx`] (SPEC_ALL inl_restore_live_operand)) >>
  fs[is_pointer_preserving_op_def, first_prov_def, AllCaseEqs()] >>
  Cases_on `z = 0` >> gvs[] >> strip_tac >>
  qexists_tac `d` >> gvs[] >> wordsLib.WORD_DECIDE_TAC
QED

Triviality inl_restore_live_binary:
  opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  MEM i.inst_opcode [ADD; SUB] /\ j.inst_opcode = i.inst_opcode /\
  inl_operands_mapped f.if_var i j /\ inl_effect_outputs f fs i j /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  i.inst_outputs = [v] /\ ~retpc_var f.if_fn v /\
  v NOTIN pointer_derived_vars f.if_fn {root} /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov PG f.if_prov i sp = SOME (b,z) /\ lookup_var v sp = SOME x /\
  inl_restore_live_affine f t i ==>
  if z = 0 then
    ?d. d <= w2n c /\ lookup_var (f.if_var v) tp = SOME (x + n2w d - n2w b)
  else FLOOKUP saved (b,z) = FLOOKUP dyn (b,z)
Proof
  simp[inl_operands_mapped_def, inl_effect_outputs_def] >> strip_tac >>
  `?l r. i.inst_operands = [l;r]` by
    (qpat_x_assum `step_inst_base i _ = _` mp_tac >>
     fs[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs()] >> metis_tac[]) >>
  fs[MEM] >>
  gvs[step_inst_base_opcode_eqs, exec_pure2_def, AllCaseEqs(), occurrence_out_def,
      out_prov_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE] >>
  rename1 `eval_operand l f.if_state = SOME lx` >>
  rename1 `eval_operand r f.if_state = SOME rx` >>
  rename1 `eval_operand (inl_map_operand f.if_var l) t = SOME ly` >>
  rename1 `eval_operand (inl_map_operand f.if_var r) t = SOME ry` >>
  mp_tac (SPEC_ALL inl_restore_live_binary_binding) >> simp[]
QED

Triviality inl_restore_live_ordinary:
  opaque_use_ok f.if_fn /\ MEM i (fn_insts f.if_fn) /\
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) (saved : (num # num) |-> num) dyn f t (c : bytes32) /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t c) fs /\
  ~MEM i.inst_opcode [INVOKE; DALLOCA; PARAM] /\
  j.inst_opcode = i.inst_opcode /\
  (MEM i.inst_opcode [ASSIGN; ADD; SUB] ==> inl_operands_mapped f.if_var i j) /\
  inl_restore_live_affine f t i /\ inl_effect_outputs f fs i j /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp ==>
  inl_scratch_live_values (pointer_derived_vars f.if_fn {root}) saved dyn
    (f with <|if_state := next_inst sp;
       if_prov := step_prov PG f.if_prov i sp;
       if_occ := occurrence_step f.if_owner HP f.if_occ i sp; if_tvar := q|>)
    (next_inst tp) c /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g (next_inst tp) c) fs
Proof
  simp[MEM] >> strip_tac >>
  `step_inst 0 C i f.if_state = OK sp` by simp[step_inst_non_invoke] >>
  `j.inst_opcode <> INVOKE` by simp[] >>
  drule_all inl_restore_target_unwritten >> strip_tac >>
  reverse conj_tac
  >- (irule inl_restore_suspended_target >> qexists_tac `t` >>
      simp[next_inst_def, lookup_var_set_inst_idx]) >>
  simp[inl_scratch_live_values_def, next_inst_def, lookup_var_set_inst_idx,
       step_prov_def, occurrence_step_def, FLOOKUP_set_prov] >>
  rpt gen_tac >> rename1 `v NOTIN pointer_derived_vars _ _ /\ _ ==> _` >>
  Cases_on `MEM v i.inst_outputs` >> simp[] >> strip_tac
  >- (Cases_on `i.inst_outputs = [v]` >> gvs[] >>
      `MEM i.inst_opcode [ASSIGN; ADD; SUB]` by
        (CCONTR_TAC >> gvs[MEM, occurrence_out_def, out_prov_def, AllCaseEqs()]) >>
      Cases_on `i.inst_opcode = ASSIGN` >> fs[]
      >- (drule_all_then mp_tac inl_restore_live_assign >> simp[]) >>
      `inl_operands_mapped f.if_var i j` by fs[MEM] >>
      mp_tac (SPEC_ALL inl_restore_live_binary) >> simp[]) >>
  `lookup_var v sp = lookup_var v f.if_state` by
    metis_tac[step_inst_preserves_lookup] >>
  fs[inl_scratch_live_values_def] >> metis_tac[]
QED

Triviality inl_restore_live_walk:
  !left right.
    RTC (inl_restore_live_step C C' site PG HP opening a mids closing r fs) left right ==>
    inliner_shape_ok_at shape C /\ param_layout_ok (FST left).if_fn /\
    extend_restore_ok (FST left).if_fn.fn_blocks opening a mids closing r /\
    inl_scratch_live_values (pointer_derived_vars (FST left).if_fn {root})
      (saved : (num # num) |-> num) dyn (FST left) (SND left) (c : bytes32) /\
    EVERY (\g. inl_scratch_live_values {} saved dyn g (SND left) c) fs ==>
    (FST right).if_fn = (FST left).if_fn /\
    inl_scratch_live_values (pointer_derived_vars (FST left).if_fn {root}) saved dyn
      (FST right) (SND right) c /\
    EVERY (\g. inl_scratch_live_values {} saved dyn g (SND right) c) fs
Proof
  ho_match_mp_tac RTC_INDUCT_RIGHT1 >> simp[pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (drule_all_then strip_assume_tac) >>
  rename1 `inl_restore_live_step C C' site PG HP opening a mids closing r fs
           (fm,tm) (ft,tt)` >>
  qpat_x_assum `inl_restore_live_step _ _ _ _ _ _ _ _ _ _ _ _ _`
    (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS) o
     REWRITE_RULE [inl_restore_live_step_def]) >>
  rename1 `step_inst_base i fm.if_state = OK sp` >>
  `param_layout_ok fm.if_fn /\
    extend_restore_ok fm.if_fn.fn_blocks opening a mids closing r` by metis_tac[] >>
  Cases_on `is_terminator i.inst_opcode` >>
  qpat_x_assum `if _ then _ else _`
    (fn th => mp_tac th >> asm_rewrite_tac []) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (MAP_EVERY assume_tac o CONJUNCTS))
  >- (`phi_prefix_length dst.bb_instructions = 0` by
        (mp_tac (Q.INST [`fn` |-> `fm.if_fn`] (SPEC_ALL inl_restore_branch_source_phi)) >> simp[]) >>
      `i.inst_opcode <> INVOKE` by fs[MEM] >>
      mp_tac (Q.INST [`f` |-> `fm`, `t` |-> `tm`, `u` |-> `tt`,
        `j` |-> `act.ia_inst`, `removed` |-> `pointer_derived_vars fm.if_fn {root}`,
        `q` |-> `(entry_taint_vars fm.if_fn sp (entry_taint with t_var := fm.if_tvar)).t_var`]
        (SPEC_ALL inl_restore_live_branch)) >> gvs[]) >>
  qpat_x_assum `inl_restore_live_cut _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_restore_live_cut_def]) >>
  `opaque_use_ok fm.if_fn` by
    (Cases_on `shape` >>
     fs[inliner_shape_ok_at_def, inliner_shape_ok_def, LET_THM, EVERY_MEM] >>
     metis_tac[]) >>
  `MEM i (fn_insts fm.if_fn)` by
    (fs[get_instruction_def, AllCaseEqs(), unitLabelMapIdentityTheory.fn_insts_MEM] >>
     metis_tac[lookup_block_MEM, EL_MEM]) >>
  `i.inst_opcode <> PARAM` by metis_tac[inl_restore_inside_no_param] >>
  `~MEM i.inst_opcode [INVOKE; DALLOCA; PARAM]` by fs[MEM] >>
  mp_tac (Q.INST [`f` |-> `fm`, `t` |-> `tm`, `j` |-> `act.ia_inst`,
    `q` |-> `(step_taint i fm.if_state sp (entry_taint with t_var := fm.if_tvar)).t_var`]
    (SPEC_ALL inl_restore_live_ordinary)) >> simp[]
QED

Theorem inl_restore_window_prefix_live_values_layout_at:
  inliner_shape_ok_at shape C /\ param_layout_ok f0.if_fn /\
  extend_restore_ok f0.if_fn.fn_blocks opening a mids closing r /\
  inl_R lo D tn sites saved ids (f0::fs) t0 /\
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ j.inst_opcode = DALLOCA /\
  inl_effect_outputs f0 fs i j /\
  step_inst_base i f0.if_state = OK sp /\ step_inst_base j t0 = OK tp /\
  saved SUBMAP dyn /\
  RTC (inl_restore_live_step C C' site PG HP opening a mids closing r fs)
    (f0 with <|if_state := next_inst sp;
       if_prov := step_prov PG f0.if_prov i sp;
       if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
       if_tvar := q|>, next_inst tp) (f,t) ==>
  inl_scratch_live_values (pointer_derived_vars f0.if_fn {v}) saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  `v IN pointer_derived_vars f0.if_fn {v}` by simp[roots_in_pointer_derived_vars] >>
  drule_all_then (strip_assume_tac o Q.SPECL [`q`, `PG`, `HP`]) inl_restore_open_live >>
  mp_tac (Q.INST [`root` |-> `v`, `c` |-> `t0.vs_fmp`,
    `left` |-> `(f0 with <|if_state := next_inst sp;
      if_prov := step_prov PG f0.if_prov i sp;
      if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
      if_tvar := q|>, next_inst tp)`, `right` |-> `(f,t)`]
    (SPEC_ALL inl_restore_live_walk)) >> simp[] >>
  disch_then (fn th => SUBGOAL_THEN (fst (dest_imp (concl th)))
    (strip_assume_tac o MP th))
  >- (qpat_x_assum `inl_scratch_live_values _ _ _ _ _ _` mp_tac >>
      simp[inl_scratch_live_values_def]) >>
  asm_rewrite_tac[]
QED

Theorem inl_restore_window_prefix_live_values_at:
  inliner_shape_ok_at shape C /\ canonical_param_prefix f0.if_fn /\
  extend_restore_ok f0.if_fn.fn_blocks opening a mids closing r /\
  inl_R lo D tn sites saved ids (f0::fs) t0 /\
  i.inst_opcode = DALLOCA /\ i.inst_outputs = [v] /\ j.inst_opcode = DALLOCA /\
  inl_effect_outputs f0 fs i j /\
  step_inst_base i f0.if_state = OK sp /\ step_inst_base j t0 = OK tp /\
  saved SUBMAP dyn /\
  RTC (inl_restore_live_step C C' site PG HP opening a mids closing r fs)
    (f0 with <|if_state := next_inst sp;
       if_prov := step_prov PG f0.if_prov i sp;
       if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
       if_tvar := q|>, next_inst tp) (f,t) ==>
  inl_scratch_live_values (pointer_derived_vars f0.if_fn {v}) saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  disch_then (MAP_EVERY assume_tac o CONJUNCTS) >>
  drule_then assume_tac canonical_param_prefix_param_layout_ok >>
  mp_tac (SPEC_ALL inl_restore_window_prefix_live_values_layout_at) >>
  asm_rewrite_tac[]
QED

Triviality inl_restore_window_closing_live_values_layout_at:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  inl_R lo D tn sites saved (inl_site_clone_ids site) (f0::fs) t0 /\
  f0.if_fn = fn /\ wf_function fn /\ param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_restore_live_execution C C' site PG HP opening a mids closing r
    fs (f0,t0,saved) (f,t,dyn) ==>
  inl_scratch_live_values removed saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  simp[inl_restore_live_execution_def, PULL_EXISTS] >>
  rpt gen_tac >> strip_tac >>
  `i.inst_outputs = [v]` by
    fs[inl_restore_live_cut_def, get_instruction_def, AllCaseEqs()] >>
  `saved SUBMAP dyn` by
    (Cases_on `ceil32 (w2n sz) = 0` >> gvs[SUBMAP_FUPDATE_FLOOKUP]) >>
  `v IN pointer_derived_vars fn {v}` by simp[roots_in_pointer_derived_vars] >>
  gvs[] >>
  drule_all_then (strip_assume_tac o Q.SPECL
    [`(step_taint i f0.if_state sp (entry_taint with t_var := f0.if_tvar)).t_var`,
     `PG`, `HP`]) inl_restore_open_live >>
  mp_tac (Q.INST [`root` |-> `v`, `c` |-> `act.ia_state.vs_fmp`,
    `left` |-> `(f0 with <|if_state := next_inst sp;
      if_prov := step_prov PG f0.if_prov i sp;
      if_occ := occurrence_step f0.if_owner HP f0.if_occ i sp;
      if_tvar := (step_taint i f0.if_state sp (entry_taint with t_var := f0.if_tvar)).t_var|>,
      next_inst tp)`, `right` |-> `(f,finish'.ia_state)`]
    (SPEC_ALL inl_restore_live_walk)) >> simp[] >>
  disch_then (fn th => SUBGOAL_THEN (fst (dest_imp (concl th)))
    (strip_assume_tac o MP th))
  >- (qpat_x_assum `inl_scratch_live_values _ _ _ _ _ _` mp_tac >>
      simp[inl_scratch_live_values_def]) >>
  conj_tac
  >- (qpat_x_assum `inl_scratch_live_values _ _ _ f _ _` mp_tac >>
      simp[inl_scratch_live_values_def]) >>
  qpat_x_assum `EVERY (\g. inl_scratch_live_values _ _ _ g finish'.ia_state _) fs` mp_tac >>
  simp[EVERY_MEM, inl_scratch_live_values_def]
QED

Theorem inl_restore_window_closing_live_values_at:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok_at shape C /\ inliner_site_fresh C ist /\
  inl_R lo D tn sites saved (inl_site_clone_ids site) (f0::fs) t0 /\
  f0.if_fn = fn /\ wf_function fn /\ canonical_param_prefix fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_restore_live_execution C C' site PG HP opening a mids closing r
    fs (f0,t0,saved) (f,t,dyn) ==>
  inl_scratch_live_values removed saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  strip_tac >>
  irule inl_restore_window_closing_live_values_layout_at >>
  simp[] >> metis_tac[canonical_param_prefix_param_layout_ok]
QED

Theorem inl_restore_window_closing_live_values:
  inl_site_layout C C' id ist ist' site /\
  inliner_shape_ok C /\ inliner_site_fresh C ist /\
  inl_R lo D tn sites saved (inl_site_clone_ids site) (f0::fs) t0 /\
  f0.if_fn = fn /\ wf_function fn /\ param_layout_ok fn /\
  extend_restore_ok fn.fn_blocks opening a mids closing r /\
  (EL a opening.bb_instructions).inst_outputs = [v] /\
  removed = pointer_derived_vars fn {v} /\
  inl_restore_live_execution C C' site PG HP opening a mids closing r
    fs (f0,t0,saved) (f,t,dyn) ==>
  inl_scratch_live_values removed saved dyn f t t0.vs_fmp /\
  EVERY (\g. inl_scratch_live_values {} saved dyn g t t0.vs_fmp) fs
Proof
  ACCEPT_TAC (REWRITE_RULE [inliner_shape_ok_at_o1]
    (Q.INST [`shape` |-> `ShapeO1`] inl_restore_window_closing_live_values_layout_at))
QED
