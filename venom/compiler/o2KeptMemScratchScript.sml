(*
 * Scratch, statements only: fmp_stage_kept_mem and its four operand helpers
 * over one frame of FmpLowering, without the whole-context stage.  Every
 * Theorem whose proof is `cheat` is a statement, not a result.
 *
 * A general form asks fmp_frame_rel_at and facts about the frame.  Two sides
 * supply those:
 *   O1  fmp_stage_ctx with fmp_stage_rel: each landed statement is a
 *       corollary (`_landed`, the landed text unchanged)
 *   O2  fmp_handoff_frame_pre (fmp_handoff_pre_kept_facts), which gives the
 *       range fact there (fmp_handoff_kept_mem)
 *)
Theory o2KeptMemScratch
Ancestors
  o2FmpHandoffFrame o2FmpLoweringHandoffDefs
  fmpStageCoverMemOperands fmpStageCoverMem fmpStageOpBase fmpStageRel
  fmpStageFocus fmpStageCoverBack fmpStageOpCode fmpRestoreCheck
  lowerDloadRangeTransport o1PassContract ptrDiscipline ptrStaticDiscipline
  pointerConfinedDefs contextCodegenRel unitMemInv unitTransformDefs
  unitShapeDefs memLocDefs venomWf venomInst venomState
  pred_set finite_map words rich_list list

(* ===== Shared hypotheses, spelt over landed definitions ===== *)

val frame = ``
  wf_function fn /\ all_reachable fn /\ active_inst fn inst s /\
  fmp_frame_rel_at infos ctx runner seed sm fmp0 raw0 eb elo lo restored
    fn fn' PG G tn.t_var s t /\
  !v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)``;

val operand = ``
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\
  MEM op inst.inst_operands /\ (!v. op = Var v ==> ~retpc_var fn v)``;

val access = ``
  opaque_use_ok fn /\ taint_ok fn tn inst s /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops)``;

val static_use = ``
  FDOM (G : string |-> num # num) SUBSET fn_pv P fn /\
  (inst.inst_opcode <> SETFMP ==> ptr_use_static_ok P (fn_pv P fn) inst)``;

(* ===== General forms ===== *)

Theorem fmp_frame_operand_back:
  ^frame /\ ^operand /\ eval_operand op t = SOME y ==>
  ?x. eval_operand op s = SOME x /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  cheat
QED

Theorem fmp_frame_clean_operand_equal:
  ^frame /\ ^operand /\ op_prov G op = NONE /\ op_taint tn op = {} ==>
  eval_operand op s = eval_operand op t
Proof
  cheat
QED

Theorem fmp_frame_size_equal:
  ^frame /\ ^access /\ ^static_use /\ ops.iao_max_size = SOME szop ==>
  eval_operand szop s = eval_operand szop t
Proof
  cheat
QED

Theorem fmp_frame_offset_observation:
  ^frame /\ ^access /\ eval_operand ops.iao_ofst t = SOME y ==>
  ?x. eval_operand ops.iao_ofst s = SOME x /\
      fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y
Proof
  cheat
QED

Theorem fmp_frame_kept_mem:
  ^frame /\ ^static_use /\ opaque_use_ok fn /\ taint_ok fn tn inst s /\
  access_ok eom G fn inst s /\ ~in_revert_forward fn s /\
  fmp_sites_ok sm fmp0 raw0 lo s.vs_fmp /\ lo < dimword (:256) /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> DRET ==>
  EVERY (\(off,len). len = 0 \/ off + len <= eom \/ fmp0 <= off)
    (inst_mem_ranges inst t)
Proof
  strip_tac >>
  `s.vs_labels = t.vs_labels` by fs[fmp_frame_rel_at_def] >>
  `!op y. MEM op inst.inst_operands /\ eval_operand op t = SOME y ==>
     ?x. eval_operand op s = SOME x` by
    (rpt strip_tac >> Cases_on `op`
     >- simp[eval_operand_def]
     >- (rename1 `MEM (Var v) inst.inst_operands` >>
         first_x_assum drule >> Cases_on `lookup_var v s` >> simp[eval_operand_def]) >>
     gvs[eval_operand_def]) >>
  `!ops szop. (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
       ops.iao_max_size = SOME szop ==> eval_operand szop s = eval_operand szop t` by
    metis_tac[fmp_frame_size_equal] >>
  drule_all ld_single_access_range_transport >> strip_tac >>
  simp[EVERY_MEM, pairTheory.FORALL_PROD] >>
  map_every qx_gen_tac [`off`, `len`] >> strip_tac >>
  `?ops x y.
     eval_operand ops.iao_ofst s = SOME x /\ eval_operand ops.iao_ofst t = SOME y /\
     off = w2n y /\
     ((mem_read_ops inst = SOME ops /\
       MEM (w2n x,len) (source_memory_read_ranges inst s)) \/
      (mem_write_ops inst = SOME ops /\
       MEM (w2n x,len) (source_memory_write_ranges inst s)))` by
    (fs[inst_mem_ranges_def] >> metis_tac[]) >>
  `fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y` by
    metis_tac[fmp_frame_offset_observation, optionTheory.SOME_11] >>
  `len <> 0 /\ (eom < w2n x + len \/ op_prov G ops.iao_ofst <> NONE) ==>
    ?b z. op_prov G ops.iao_ofst = SOME (b,z) /\
          b <= w2n x /\ w2n x + len <= b+z` by
    (gvs[access_ok_def] >> rpt strip_tac >>
     `?v b z. ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (b,z) /\
               b <= w2n x /\ len + w2n x <= b+z` by metis_tac[] >>
     gvs[op_prov_def]) >>
  gvs[] >> drule fmp_value_range_covered_bounded >>
  disch_then drule >> disch_then drule >>
  disch_then (qspecl_then [`len`, `eom`] mp_tac) >> simp[]
QED

(* ===== The landed statements, text unchanged ===== *)

(* From fmp_frame_operand_back. *)
Theorem fmp_stage_operand_back_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  eval_operand op t = SOME y ==>
  ?x. eval_operand op s = SOME x /\
      fmp_value_rel sm (op_prov G op) (op_taint tn op) x y
Proof
  cheat
QED

(* From fmp_frame_clean_operand_equal. *)
Theorem fmp_stage_clean_operand_equal_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  inst.inst_opcode <> PHI /\ inst.inst_opcode <> SETFMP /\ MEM op inst.inst_operands /\
  (!v. op = Var v ==> ~retpc_var fn v) /\
  op_prov G op = NONE /\ op_taint tn op = {} ==>
  eval_operand op s = eval_operand op t
Proof
  cheat
QED

(* From fmp_frame_size_equal. *)
Theorem fmp_stage_size_equal_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
  ops.iao_max_size = SOME szop ==>
  eval_operand szop s = eval_operand szop t
Proof
  cheat
QED

(* From fmp_frame_offset_observation. *)
Theorem fmp_stage_offset_observation_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts /\
  (mem_read_ops inst = SOME ops \/ mem_write_ops inst = SOME ops) /\
  eval_operand ops.iao_ofst t = SOME y ==>
  ?x. eval_operand ops.iao_ofst s = SOME x /\
      fmp_value_rel sm (op_prov G ops.iao_ofst) {} x y
Proof
  cheat
QED

(* From fmp_frame_kept_mem. *)
Theorem fmp_stage_kept_mem_landed:
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
  fmp0 = w2n vs'.vs_initial_fmp /\ raw0 = w2n fmp /\
  frame_reachable F vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  ~s.vs_halted /\ ~in_revert_forward fn s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~MEM inst.inst_opcode [INVOKE; DALLOCA; RETPC_PARAM; PHI] /\
  fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts ==>
  EVERY (\(off,len). len = 0 \/ off + len <= eom \/ fmp0 <= off)
    (inst_mem_ranges inst t)
Proof
  strip_tac >> drule_all fmp_stage_frame_facts >> strip_tac >>
  `inst.inst_opcode <> DRET /\ inst.inst_opcode <> PHI` by
    (drule_all fmp_stage_active_facts >> strip_tac >> fs[pre_fmp_opcode_def]) >>
  `wf_function fn /\ all_reachable fn /\ opaque_use_ok fn` by
    fs[o1_fn_shape_def, fn_shape_ok_def, make_ssa_input_ok_def] >>
  `!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)` by
    metis_tac[fmp_stage_src_defined] >>
  `fn_static_ptr_ok P fn` by fs[EVERY_MEM] >>
  `FDOM G SUBSET fn_pv P fn /\
   (inst.inst_opcode <> SETFMP ==> ptr_use_static_ok P (fn_pv P fn) inst)` by
    metis_tac[fmp_stage_prov_support, fmp_static_use_retained] >>
  `lo < dimword (:256)` by metis_tac[fmp_mem_frontier_bound] >>
  `access_ok eom G fn inst s /\ taint_ok fn tn inst s` by metis_tac[] >>
  qpat_assum `fmp_stage_rel D C' sm fmp0 raw0 eom restored stk PG G tn fn s lo t ts`
    (strip_assume_tac o REWRITE_RULE [fmp_stage_rel_focus_iff]) >>
  fs[fmp_focus_rel_at_def] >>
  mp_tac (Q.INST [`eb` |-> `fmp_frame_base raw0 stk`,
    `elo` |-> `fmp_frame_lo fmp0 ts`] fmp_frame_kept_mem) >>
  asm_simp_tac bool_ss [] >> simp[]
QED

(* ===== The O2 frame precondition ===== *)

(* The readings consumed so far and those left make up the list that the
   static invariant is stated for. *)
val filling = ``
  (fr.hfr_filling = p ++ zs0 \/
   zs0 = [] /\ isPREFIX fr.hfr_filling p /\
   EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) p))``;

(* What the general forms ask, at fr's function. *)
Theorem fmp_handoff_pre_kept_facts:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn inst s t /\ ^filling /\
  ~decode_stop G tn fr.hfr_fn s /\ inst.inst_opcode <> PHI ==>
  wf_function fr.hfr_fn /\ all_reachable fr.hfr_fn /\
  opaque_use_ok fr.hfr_fn /\ active_inst fr.hfr_fn inst s /\
  inst.inst_opcode <> DRET /\
  (!v. MEM (Var v) inst.inst_operands ==> IS_SOME (lookup_var v s)) /\
  (?seed.
     fmp_frame_rel_at fr.hfr_infos fr.hfr_context fr.hfr_runner seed sm
       (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp)
       (fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack) fr.hfr_entry_lo lo
       restored fr.hfr_fn fr.hfr_fn' fr.hfr_params G tn.t_var s t) /\
  fmp_sites_ok sm (w2n fr.hfr_root.vs_initial_fmp) (w2n fr.hfr_raw_fmp) lo
    s.vs_fmp /\ lo < dimword (:256) /\
  access_ok fr.hfr_eom G fr.hfr_fn inst s /\ taint_ok fr.hfr_fn tn inst s /\
  ?P. FDOM G SUBSET fn_pv P fr.hfr_fn /\
      (inst.inst_opcode <> SETFMP ==>
         ptr_use_static_ok P (fn_pv P fr.hfr_fn) inst)
Proof
  cheat
QED

(* From fmp_frame_kept_mem and fmp_handoff_pre_kept_facts. *)
Theorem fmp_handoff_kept_mem:
  fmp_handoff_frame_pre fr restored D p sm lo fl G tn inst s t /\ ^filling /\
  ~decode_stop G tn fr.hfr_fn s /\ ~in_revert_forward fr.hfr_fn s /\
  inst.inst_opcode <> PHI ==>
  EVERY (\(off,len). len = 0 \/ off + len <= fr.hfr_eom \/
                     w2n fr.hfr_root.vs_initial_fmp <= off)
    (inst_mem_ranges inst t)
Proof
  cheat
QED
