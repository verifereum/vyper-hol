(*
 * FmpLowering keeps make_ssa_input_ok.
 *
 * Lowering keeps labels, CFG edges and every PHI where it was.  Within a
 * block it replaces each instruction by a short run whose new variables
 * come from the supply and are defined before their uses in that run, and
 * inserts two kinds of instruction that read variables:
 *   - restores (runner := base) before a planned point, whose base the
 *     reclaim analysis proves written on every path to that point
 *     (analyze_fmp_reclaims_target_defined);
 *   - uses of the fresh runner, which the root instruction defines in the
 *     entry block, ahead of every body instruction there.
 * Every other use is an original use at a corresponding position, and
 * every original output survives, so original definitions still reach
 * their uses.  Distinct instruction ids pin a use to one position of its
 * block, which def_on_all_paths needs.
 *
 * TOP-LEVEL:
 *   fmp_lower_function_make_ssa_input_ok
 *)
Theory fmpStepMakeSsa
Ancestors
  lowerDloadMakeSsaInput
  fmpStepReclaimDefined fmpStepRetpcShape fmpStepShape fmpStepLayout
  fmpStepRewrite fmpStepRewriteSupply fmpStepRewriteOrigin
  fmpLowerIndexedProps fmpLowerProps fmpLowerDefs
  fmpAnalysisProps fmpAnalysisDefs o1PassContract cfgWf venomWf venomInst
  irSupply venomFnScheduleRunner dretDesugarProofs cfgNormSupplyProofs list
  rich_list arithmetic

(* ===== One instruction ===== *)

Theorem fmp_lower_inst_use_position[local]:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  m < LENGTH out /\ (EL m out).inst_opcode <> PHI /\
  MEM (Var v) (EL m out).inst_operands ==>
  (inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands) \/
  v = runner \/
  ?m'. m' < m /\ MEM v (EL m' out).inst_outputs
Proof
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (rpt strip_tac >>
      gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs()] >>
      `m = 0 \/ m = 1 \/ m = 2 \/ m = 3` by decide_tac >>
      gvs[mk_inst_def] >> rpt disj2_tac >>
      FIRST [qexists `0` >> simp[] >> NO_TAC,
             qexists `1` >> simp[] >> NO_TAC,
             qexists `2` >> simp[] >> NO_TAC]) >>
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, AllCaseEqs(), mk_inst_def] >>
  TRY (`m = 0` by decide_tac) >> gvs[MEM_APPEND] >>
  TRY (drule fmp_resolve_invoke_some >> strip_tac >> gvs[MEM_APPEND] >>
       qpat_x_assum `MEM _ (if _ then _ else _)` mp_tac >> rw[] >> NO_TAC) >>
  TRY (drule fmp_resolve_invoke_some >> strip_tac >> gvs[MEM_APPEND] >>
       NO_TAC) >>
  Cases_on `inst.inst_operands` >> gvs[MEM_LAST] >>
  drule MEM_FRONT >> simp[]
QED

Theorem fmp_lower_inst_output_kept[local]:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  MEM w inst.inst_outputs ==>
  ?j. MEM j out /\ MEM w j.inst_outputs
Proof
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (rpt strip_tac >>
      gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs(),
          mk_inst_def] >>
      simp[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs()] >>
  simp[MEM_APPEND]
QED

Theorem fmp_lower_inst_output_count[local]:
  fmp_lower_inst infos ctx runner s inst = SOME (out,s') /\
  MEM v s.irs_used_vars /\ v <> runner ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) out) <=
  LENGTH (FILTER (\i. MEM v i.inst_outputs) [inst])
Proof
  Cases_on `inst.inst_opcode = DALLOCA`
  >- (rpt strip_tac >>
      gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs()] >>
      rpt (drule (cj 1 fresh_ir_var_contract) >> strip_tac >>
           dxrule (cj 2 fresh_ir_var_contract) >> strip_tac) >>
      gvs[mk_inst_def] >> rw[] >> gvs[]) >>
  rpt strip_tac >>
  gvs[fmp_lower_inst_def, fmp_lower_inst_shape_def, AllCaseEqs()] >>
  rw[] >> gvs[MEM_APPEND]
QED

(* ===== Restores ===== *)

Theorem fmp_emit_restores_outputs[local]:
  fmp_emit_restores runner s bases = (out,s') /\ MEM j out ==>
  j.inst_outputs = [runner] /\
  ?base. MEM base bases /\ j.inst_operands = [Var base] /\
         j.inst_opcode = ASSIGN
Proof
  strip_tac >> drule_all fmp_emit_restores_assign_origin >> strip_tac >>
  gvs[mk_inst_def] >> metis_tac[]
QED

(* ===== One block ===== *)

(* Each use in a lowered block is an original use at a corresponding
   source position j, a planned restore at j, the runner, or a value
   written earlier in the lowered block; whatever the source writes
   before j, the lowered block writes before the use. *)
Theorem fmp_lower_indexed_use_position[local]:
  !insts k s restores out leftover s'.
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') ==>
  !j' v. j' < LENGTH out /\ (EL j' out).inst_opcode <> PHI /\
    MEM (Var v) (EL j' out).inst_operands ==>
    ?j. j < LENGTH insts /\
      (!i w. i < j /\ MEM w (EL i insts).inst_outputs ==>
         ?i'. i' < j' /\ MEM w (EL i' out).inst_outputs) /\
      (((EL j insts).inst_opcode <> PHI /\
        MEM (Var v) (EL j insts).inst_operands) \/
       MEM ((label,k + j),v) restores \/ v = runner \/
       ?i'. i' < j' /\ MEM v (EL i' out).inst_outputs)
Proof
  Induct >- simp[fmp_lower_indexed_def] >>
  simp[fmp_lower_indexed_cons] >> rpt gen_tac >> strip_tac >>
  rpt gen_tac >> strip_tac >> gvs[] >>
  drule fmp_select_point_restores_once >> strip_tac >>
  Cases_on `j' < LENGTH prefix`
  >- (`MEM (EL j' prefix) prefix` by simp[EL_MEM] >>
      drule_all fmp_emit_restores_outputs >> strip_tac >>
      gvs[EL_APPEND_EQN] >> qexists `0` >> simp[]) >>
  Cases_on `j' < LENGTH prefix + LENGTH head`
  >- (`EL j' (prefix ++ head ++ tail) = EL (j' - LENGTH prefix) head` by
        simp[EL_APPEND_EQN] >>
      qabbrev_tac `m = j' - LENGTH prefix` >>
      `m < LENGTH head` by simp[Abbr `m`] >>
      `(EL m head).inst_opcode <> PHI /\
       MEM (Var v) (EL m head).inst_operands` by metis_tac[] >>
      drule_all fmp_lower_inst_use_position >> strip_tac >>
      qexists `0` >> simp[] >>
      disj2_tac >> disj2_tac >> disj2_tac >>
      qexists `LENGTH prefix + m'` >> simp[EL_APPEND_EQN, Abbr `m`]) >>
  `EL j' (prefix ++ head ++ tail) =
   EL (j' - (LENGTH prefix + LENGTH head)) tail` by simp[EL_APPEND_EQN] >>
  `j' - (LENGTH prefix + LENGTH head) < LENGTH tail` by gvs[] >>
  gvs[] >>
  first_x_assum drule >>
  disch_then (qspecl_then [`j' - (LENGTH prefix + LENGTH head)`, `v`] mp_tac) >>
  simp[] >> strip_tac >>
  (qexists `SUC j` >> simp[] >> TRY conj_tac
  >- (Cases >> simp[] >> rpt strip_tac
      >- (drule_all fmp_lower_inst_output_kept >> strip_tac >>
          qpat_x_assum `MEM _ head`
            (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
          rename1 `nn < LENGTH head` >>
          qexists `LENGTH prefix + nn` >> gvs[EL_APPEND_EQN]) >>
      qpat_x_assum `!i w. i < j /\ MEM w _ ==> _` drule_all >>
      disch_then (qx_choose_then `ii` strip_assume_tac) >>
      qexists `ii + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
  gvs[ADD_CLAUSES] >>
  disj2_tac >> disj2_tac >> disj2_tac >>
  qexists `i' + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN])
QED

Theorem fmp_lower_indexed_output_kept[local]:
  !insts k s restores out leftover s'.
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') ==>
  !i w. MEM i insts /\ MEM w i.inst_outputs ==>
    ?i'. MEM i' out /\ MEM w i'.inst_outputs
Proof
  Induct >- simp[fmp_lower_indexed_def] >>
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[MEM_APPEND]
  >- (drule_all fmp_lower_inst_output_kept >> metis_tac[]) >>
  first_x_assum drule >> disch_then drule_all >> metis_tac[]
QED

Theorem fmp_lower_indexed_output_count[local]:
  !insts k s restores out leftover s'.
  fmp_lower_indexed infos ctx runner label k s restores insts =
    SOME (out,leftover,s') /\ ir_supply_inst_ok s /\
  MEM v s.irs_used_vars /\ v <> runner ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) out) <=
  LENGTH (FILTER (\i. MEM v i.inst_outputs) insts)
Proof
  Induct >- simp[fmp_lower_indexed_def] >>
  simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[FILTER_APPEND] >>
  drule_all fmp_emit_restores_supply >> strip_tac >>
  drule_all fmp_lower_inst_supply >> strip_tac >>
  `MEM v s0.irs_used_vars /\ MEM v s1.irs_used_vars` by
    gvs[dret_supply_extends_def] >>
  `FILTER (\i. MEM v i.inst_outputs) prefix = []` by
    (simp[FILTER_EQ_NIL, EVERY_MEM] >> rpt strip_tac >>
     drule_all fmp_emit_restores_outputs >> strip_tac >> gvs[]) >>
  drule_all fmp_lower_inst_output_count >> strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  Cases_on `MEM v h.inst_outputs` >> gvs[]
QED

(* ===== All blocks ===== *)

Theorem fmp_lower_blocks_correspond[local]:
  !bbs s restores out leftover s'.
  fmp_lower_blocks infos ctx runner s restores bbs =
    SOME (FmpBlocksResult out leftover s') ==>
  LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
    (!i w. MEM i bb.bb_instructions /\ MEM w i.inst_outputs ==>
       ?i'. MEM i' bb'.bb_instructions /\ MEM w i'.inst_outputs) /\
    (!j' v. j' < LENGTH bb'.bb_instructions /\
       (EL j' bb'.bb_instructions).inst_opcode <> PHI /\
       MEM (Var v) (EL j' bb'.bb_instructions).inst_operands ==>
       ?j. j < LENGTH bb.bb_instructions /\
         (!i w. i < j /\ MEM w (EL i bb.bb_instructions).inst_outputs ==>
            ?i'. i' < j' /\ MEM w (EL i' bb'.bb_instructions).inst_outputs) /\
         (((EL j bb.bb_instructions).inst_opcode <> PHI /\
           MEM (Var v) (EL j bb.bb_instructions).inst_operands) \/
          MEM ((bb.bb_label,j),v) restores \/ v = runner \/
          ?i'. i' < j' /\ MEM v (EL i' bb'.bb_instructions).inst_outputs)))
    bbs out
Proof
  Induct >- simp[fmp_lower_blocks_def] >>
  simp[fmp_lower_blocks_def, AllCaseEqs()] >> rpt gen_tac >> strip_tac >>
  gvs[] >> rpt conj_tac
  >- (drule fmp_lower_indexed_output_kept >> simp[])
  >- (drule fmp_lower_indexed_use_position >> simp[]) >>
  drule fmp_lower_indexed_leftover >> strip_tac >>
  first_x_assum drule >> match_mp_tac LIST_REL_mono >>
  rpt gen_tac >> simp[] >> strip_tac >> simp[] >>
  conj_tac >- metis_tac[] >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
  qexists `j` >> gvs[] >> metis_tac[]
QED

Theorem fmp_lower_blocks_output_count[local]:
  !bbs s restores out leftover s'.
  fmp_lower_blocks infos ctx runner s restores bbs =
    SOME (FmpBlocksResult out leftover s') /\ ir_supply_inst_ok s /\
  MEM v s.irs_used_vars /\ v <> runner ==>
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks out)) <=
  LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bbs))
Proof
  Induct >- simp[fmp_lower_blocks_def, fn_insts_blocks_def] >>
  simp[fmp_lower_blocks_def, AllCaseEqs()] >> rpt strip_tac >>
  gvs[fn_insts_blocks_def, FILTER_APPEND] >>
  drule_all fmp_lower_indexed_output_count >> strip_tac >>
  drule_all fmp_lower_indexed_supply >> strip_tac >>
  first_x_assum drule >> impl_tac >- gvs[dret_supply_extends_def] >>
  simp[]
QED

(* ===== The entry block ===== *)

(* Installing the root keeps the parameter prefix, replaces the optional
   RETPC parameter by one with the same outputs, and inserts the root,
   which writes the runner, before the body; so a runner use in the body
   becomes a use of a value written earlier in the block. *)
Theorem fmp_root_block_correspond[local]:
  !P bi ei fi users pc sfx tail xs r runner.
  bi = users ++ pc ++ sfx /\ ei = users ++ pc ++ tail /\
  fi = users ++ xs ++ tail /\
  LENGTH pc <= 1 /\ LENGTH xs = LENGTH pc + 1 /\
  MEM r xs /\ r.inst_outputs = [runner] /\
  (!i w. MEM i pc /\ MEM w i.inst_outputs ==>
     ?i'. MEM i' xs /\ MEM w i'.inst_outputs) /\
  (!m v. m < LENGTH xs /\ (EL m xs).inst_opcode <> PHI /\
     MEM (Var v) (EL m xs).inst_operands ==>
     m < LENGTH pc /\ EL m xs = EL m pc) /\
  (!i w. MEM i bi /\ MEM w i.inst_outputs ==>
     ?i'. MEM i' ei /\ MEM w i'.inst_outputs) /\
  (!j' v. j' < LENGTH ei /\ (EL j' ei).inst_opcode <> PHI /\
     MEM (Var v) (EL j' ei).inst_operands ==>
     ?j. j < LENGTH bi /\
       (!i w. i < j /\ MEM w (EL i bi).inst_outputs ==>
          ?i'. i' < j' /\ MEM w (EL i' ei).inst_outputs) /\
       (((EL j bi).inst_opcode <> PHI /\ MEM (Var v) (EL j bi).inst_operands) \/
        P j v \/ v = runner \/
        ?i'. i' < j' /\ MEM v (EL i' ei).inst_outputs)) ==>
  (!i w. MEM i bi /\ MEM w i.inst_outputs ==>
     ?i'. MEM i' fi /\ MEM w i'.inst_outputs) /\
  (!j' v. j' < LENGTH fi /\ (EL j' fi).inst_opcode <> PHI /\
     MEM (Var v) (EL j' fi).inst_operands ==>
     ?j. j < LENGTH bi /\
       (!i w. i < j /\ MEM w (EL i bi).inst_outputs ==>
          ?i'. i' < j' /\ MEM w (EL i' fi).inst_outputs) /\
       (((EL j bi).inst_opcode <> PHI /\ MEM (Var v) (EL j bi).inst_operands) \/
        P j v \/
        ?i'. i' < j' /\ MEM v (EL i' fi).inst_outputs))
Proof
  rpt gen_tac >> strip_tac >> conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!i w. MEM i bi /\ _ ==> _` drule_all >> strip_tac >>
      gvs[MEM_APPEND] >> metis_tac[]) >>
  rpt strip_tac >>
  Cases_on `j' < LENGTH users`
  >- (qexists `j'` >> gvs[EL_APPEND_EQN] >> rpt strip_tac >>
      qexists `i` >> gvs[EL_APPEND_EQN]) >>
  Cases_on `j' < LENGTH users + LENGTH xs`
  >- (`(EL (j' - LENGTH users) xs).inst_opcode <> PHI /\
       MEM (Var v) (EL (j' - LENGTH users) xs).inst_operands` by
        gvs[EL_APPEND_EQN] >>
      `j' - LENGTH users < LENGTH xs` by decide_tac >>
      qpat_x_assum `!m v. m < LENGTH xs /\ _ ==> _` drule_all >>
      strip_tac >>
      `j' = LENGTH users /\ LENGTH pc = 1` by decide_tac >>
      qexists `j'` >> gvs[EL_APPEND_EQN] >> rpt strip_tac >>
      qexists `i` >> gvs[EL_APPEND_EQN]) >>
  `j' - 1 < LENGTH ei /\ EL j' fi = EL (j' - 1) ei` by
    gvs[EL_APPEND_EQN] >>
  `!i' w. i' < j' - 1 /\ MEM w (EL i' ei).inst_outputs ==>
          ?i''. i'' < j' /\ MEM w (EL i'' fi).inst_outputs` by
    (rpt strip_tac >>
     Cases_on `i' < LENGTH users`
     >- (qexists `i'` >> gvs[EL_APPEND_EQN]) >>
     Cases_on `i' < LENGTH users + LENGTH pc`
     >- (`MEM (EL (i' - LENGTH users) pc) pc` by simp[EL_MEM] >>
         `MEM w (EL (i' - LENGTH users) pc).inst_outputs` by
           gvs[EL_APPEND_EQN] >>
         qpat_x_assum `!i w. MEM i pc /\ _ ==> _` drule_all >>
         disch_then (qx_choose_then `x0` strip_assume_tac) >>
         qpat_x_assum `MEM x0 xs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         rename1 `nn < LENGTH xs` >>
         qexists `LENGTH users + nn` >> gvs[EL_APPEND_EQN]) >>
     qexists `i' + 1` >> gvs[EL_APPEND_EQN]) >>
  qpat_x_assum `!j' v. j' < LENGTH ei /\ _ ==> _`
    (qspecl_then [`j' - 1`, `v`] mp_tac) >>
  impl_tac >- gvs[] >>
  disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
    (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
  qexists `j` >> rpt conj_tac
  >- simp[]
  >- (rpt strip_tac >>
      qpat_x_assum `!i w. i < j /\ _ ==> _` drule_all >> strip_tac >>
      qpat_x_assum `!i' w. i' < j' - 1 /\ _ ==> _` drule_all >>
      metis_tac[]) >>
  qpat_x_assum `_ \/ _ \/ _` strip_assume_tac
  >- metis_tac[]
  >- metis_tac[]
  >- (qpat_x_assum `MEM r xs` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `nn < LENGTH xs` >> disj2_tac >> disj2_tac >>
      qexists `LENGTH users + nn` >> gvs[EL_APPEND_EQN]) >>
  disj2_tac >> disj2_tac >>
  qpat_x_assum `!i' w. i' < j' - 1 /\ _ ==> _` drule_all >> metis_tac[]
QED

(* ===== The rewrite branch ===== *)

(* Without DRET or RETFMP the function does not publish, so the rewrite
   branch is taken because it needs the runner, and installs a root. *)
Theorem fmp_info_not_publishing[local]:
  fmp_info_valid ctx infos /\
  lookup_function fn.fn_name ctx.ctx_functions = SOME fn /\
  fn.fn_fmp_signature = NONE /\ FLOOKUP infos fn.fn_name = SOME info /\
  EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) (fn_insts fn) ==>
  ~info.fi_publishes_fmp
Proof
  strip_tac >>
  `MEM fn ctx.ctx_functions` by
    metis_tac[venomInstTheory.lookup_function_MEM] >>
  gvs[fmp_info_valid_def] >>
  qpat_x_assum
    `!fn. MEM fn ctx.ctx_functions /\ fn.fn_fmp_signature = NONE ==> _`
    (qspec_then `fn` mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  drule fmp_join_target_info_publishes_iff >> simp[] >> strip_tac >>
  `!insts. EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) insts ==>
           ~(fmp_scan_insts insts).fi_publishes_fmp` by
    (Induct >>
     simp[fmp_scan_insts_def, fmp_info_bottom_def, fmp_info_join_def,
          fmp_opcode_publishes_fmp_def] >>
     rpt strip_tac >> gvs[]) >>
  gvs[fmp_direct_info_def]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  rw[fmp_make_root_layout_def] >>
  gvs[AllCaseEqs(), mk_inst_def, set_param_index_def,
      callLayoutDefsTheory.OPTION_TO_LIST_def]
QED
*)
Theorem fmp_make_root_layout_root[local]:
  fmp_make_root_layout ctx fn info runner s =
    SOME (FmpRootLayout n root newpc s') /\
  split_fmp_entry fn = SOME (FmpEntryLayout users oldpc sfx) /\
  info.fi_needs_fmp ==>
    (if fn_is_context_entry ctx fn then
       root = NONE /\ newpc = oldpc
     else
       (?r. root = SOME r /\ r.inst_outputs = [runner] /\
            (!v. ~MEM (Var v) r.inst_operands)) /\
       (!i v. MEM i (OPTION_TO_LIST newpc) ==>
              ~MEM (Var v) i.inst_operands))
Proof
  strip_tac >>
  Cases_on `fn_is_context_entry ctx fn`
  >- gvs[fmp_make_root_layout_def] >>
  Cases_on `oldpc` >> gvs[fmp_make_root_layout_def] >>
  Cases_on `fresh_inst_id s` >>
  gvs[mk_inst_def, set_param_index_def,
      callLayoutDefsTheory.OPTION_TO_LIST_def]
QED

(* What installing the root puts between the parameters and the body. *)
Theorem fmp_root_insert_facts[local]:
  !b oldpc newpc r xs runner.
  (newpc = NONE <=> oldpc = NONE) /\
  MAP (\i. (i.inst_id,i.inst_outputs)) (OPTION_TO_LIST newpc) =
  MAP (\i. (i.inst_id,i.inst_outputs)) (OPTION_TO_LIST oldpc) /\
  r.inst_outputs = [runner] /\ (!v. ~MEM (Var v) r.inst_operands) /\
  (b ==> newpc = oldpc) /\
  (~b ==> !i v. MEM i (OPTION_TO_LIST newpc) ==>
            ~MEM (Var v) i.inst_operands) /\
  xs = (if b then OPTION_TO_LIST oldpc ++ [r]
        else [r] ++ OPTION_TO_LIST newpc) ==>
  LENGTH (OPTION_TO_LIST oldpc) <= 1 /\
  LENGTH xs = LENGTH (OPTION_TO_LIST oldpc) + 1 /\ MEM r xs /\
  (!i w. MEM i (OPTION_TO_LIST oldpc) /\ MEM w i.inst_outputs ==>
     ?i'. MEM i' xs /\ MEM w i'.inst_outputs) /\
  (!m v. m < LENGTH xs /\ (EL m xs).inst_opcode <> PHI /\
     MEM (Var v) (EL m xs).inst_operands ==>
     m < LENGTH (OPTION_TO_LIST oldpc) /\
     EL m xs = EL m (OPTION_TO_LIST oldpc)) /\
  (!v. v <> runner ==>
     LENGTH (FILTER (\i. MEM v i.inst_outputs) xs) <=
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (OPTION_TO_LIST oldpc)))
Proof
  rpt gen_tac >> Cases_on `b` >> Cases_on `newpc` >> Cases_on `oldpc` >>
  rw[callLayoutDefsTheory.OPTION_TO_LIST_def] >> gvs[] >>
  TRY (Cases_on `m` >> gvs[] >> TRY (Cases_on `n` >> gvs[]) >> NO_TAC) >>
  rw[] >> gvs[LEFT_AND_OVER_OR, RIGHT_AND_OVER_OR, EXISTS_OR_THM]
QED

Theorem fmp_plan_alist_flookup[local]:
  MEM ((l,j),v) (fmp_plan_to_alist fn plan) ==> FLOOKUP plan (l,j) = SOME v
Proof
  simp[MEM_fmp_plan_to_alist]
QED

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs()] >>
  rpt strip_tac >> gvs[]
  >~ [`fn.fn_fmp_signature = SOME sig`]
  >- (disj1_tac >> qexists `SOME sig` >>
      simp[ir_function_component_equality]) >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (disj1_tac >> simp[ir_function_component_equality]) >>
  `~info.fi_publishes_fmp` by
    (irule fmp_pre_fmp_syntax_ok_not_publishing >> gvs[fmp_lower_input_def] >>
     metis_tac[]) >>
  gvs[] >> disj2_tac >>
  Cases_on `root_layout` >> gvs[] >>
  rename1 `fmp_make_root_layout ctx fn info runner s1 =
             SOME (FmpRootLayout n root newpc s2)` >>
  rename1 `fmp_lower_blocks _ _ _ s2 _ _ =
             SOME (FmpBlocksResult lowered [] s3)` >>
  qexistsl [`infos`, `plan`, `runner`] >> simp[] >>
  `?users oldpc sfx.
     split_fmp_entry fn = SOME (FmpEntryLayout users oldpc sfx)` by
    (gvs[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >>
  drule_all fmp_make_root_layout_root >> strip_tac >>
  drule_all fmp_make_root_layout_seed_correspondence >> strip_tac >>
  drule fmpStepOpaqueTheory.fmp_make_root_layout_used_vars >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  rename1 `fn.fn_blocks = b0::brest` >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  rename1 `lowered = e0::erest` >>
  rename1 `e0.bb_instructions = _ ++ _ ++ etail` >>
  `option_CASE oldpc [] (\i. [i]) = OPTION_TO_LIST oldpc` by
    (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  gvs[] >>
  drule_all fmp_install_root_exact_prefix >> strip_tac >> gvs[] >>
  `~MEM runner s.irs_used_vars /\
   s1.irs_used_vars = runner :: s.irs_used_vars` by
    metis_tac[fresh_ir_var_contract] >>
  `ir_supply_inst_ok s1` by metis_tac[fresh_ir_var_inst_ok] >>
  `ir_supply_inst_ok s2` by metis_tac[fmp_make_root_layout_inst_ok] >>
  `!v. MEM v s.irs_used_vars ==>
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (e0::erest))) <=
     LENGTH (FILTER (\i. MEM v i.inst_outputs)
               (fn_insts_blocks (b0::brest)))` by
    (rpt strip_tac >> drule_then irule fmp_lower_blocks_output_count >>
     gvs[] >> strip_tac >> gvs[]) >>
  drule fmp_lower_blocks_correspond >>
  qpat_x_assum `fn.fn_blocks = b0::brest`
    (fn th => REWRITE_TAC [th, LIST_REL_def] >> assume_tac th) >>
  BETA_TAC >> strip_tac >>
  `fn_entry_label fn = SOME b0.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `~MEM b0.bb_label (MAP (\b. b.bb_label) brest)` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  qabbrev_tac `xs = if fn_is_context_entry ctx fn
                    then OPTION_TO_LIST oldpc ++ [r]
                    else [r] ++ OPTION_TO_LIST newpc` >>
  `!a. (if fn_is_context_entry ctx fn then
          users ++ OPTION_TO_LIST oldpc ++ OPTION_TO_LIST (SOME r) ++ a
        else users ++ OPTION_TO_LIST (SOME r) ++ OPTION_TO_LIST newpc ++ a) =
       users ++ xs ++ a` by
    rw[Abbr `xs`, callLayoutDefsTheory.OPTION_TO_LIST_def] >>
  pop_assum (fn th => REWRITE_TAC [th]) >>
  qspecl_then [`fn_is_context_entry ctx fn`, `oldpc`, `newpc`, `r`, `xs`,
               `runner`] mp_tac fmp_root_insert_facts >>
  impl_tac >- simp[Abbr `xs`] >> strip_tac >>
  qspecl_then [`\j v. MEM ((b0.bb_label,j),v) (fmp_plan_to_alist fn plan)`,
               `b0.bb_instructions`, `e0.bb_instructions`,
               `users ++ xs ++ etail`,
               `users`, `OPTION_TO_LIST oldpc`, `sfx`, `etail`, `xs`, `r`,
               `runner`] mp_tac fmp_root_block_correspond >>
  BETA_TAC >>
  impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[]) >>
  strip_tac >>
  rpt conj_tac
  >- simp[]
  >- simp[]
  >- (rpt strip_tac >>
      qpat_x_assum `!i w. MEM i b0.bb_instructions /\ _ ==> _`
        (qspecl_then [`i`, `w`] mp_tac) >> simp[])
  >- (rpt strip_tac >>
      qpat_x_assum `!j' v. j' < LENGTH (users ++ xs ++ etail) /\ _ ==> _`
        drule_all >>
      disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
      qexists `j` >> rpt conj_tac
      >- gvs[]
      >- (rpt strip_tac >>
          qpat_x_assum `!i w. i < j /\ _ ==> _`
            (qspecl_then [`i`, `w`] mp_tac) >> gvs[]) >>
      qpat_x_assum `_ \/ _` strip_assume_tac >> gvs[] >>
      metis_tac[fmp_plan_alist_flookup])
  >- (qpat_x_assum `LIST_REL _ brest erest` mp_tac >>
      simp[LIST_REL_EL_EQN] >> strip_tac >> qx_gen_tac `n` >> strip_tac >>
      first_x_assum (qspec_then `n` mp_tac) >> simp[] >> strip_tac >>
      `(EL n brest).bb_label <> b0.bb_label` by
        (strip_tac >> qpat_x_assum `~MEM b0.bb_label _` mp_tac >>
         simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
      simp[] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
      qpat_x_assum `!j' v. j' < LENGTH (EL n erest).bb_instructions /\ _ ==> _`
        drule_all >> strip_tac >>
      qexists `j` >> simp[] >>
      metis_tac[fmp_plan_alist_flookup])
  >- (qexists `r` >> simp[])
  >- (rpt strip_tac >>
      `v <> runner` by (strip_tac >> gvs[]) >>
      qpat_x_assum `!v. v <> runner ==> _` drule >> strip_tac >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> strip_tac >>
      gvs[fn_insts_def, fn_insts_blocks_def, FILTER_APPEND])
QED
*)
(* Proof before the SETFMP redraft - scratch break count, job 1996411 proof
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs(), LET_THM] >>
  rpt strip_tac >> gvs[]
  >~ [`fn.fn_fmp_signature = SOME sig`]
  >- (disj1_tac >> qexists `SOME sig` >>
      simp[ir_function_component_equality]) >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (disj1_tac >> simp[ir_function_component_equality]) >>
  `~info.fi_publishes_fmp` by
    (irule fmp_info_not_publishing >> gvs[fmp_lower_input_def] >>
     metis_tac[]) >>
  gvs[] >> disj2_tac >>
  qpat_x_assum `fmp_signature_syntax_wf _ _` kall_tac >>
  qpat_x_assum `fmp_checked_seal _ _ _ _ = _` kall_tac >>
  rename1 `fmp_make_root_layout ctx fn info runner s1 =
             SOME (FmpRootLayout n root newpc s2)` >>
  `?users oldpc sfx.
     split_fmp_entry fn = SOME (FmpEntryLayout users oldpc sfx)` by
    (fs[fmp_lower_input_def] >> metis_tac[optionTheory.IS_SOME_EXISTS,
                                          fmp_entry_layout_nchotomy]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >>
  drule_all fmp_make_root_layout_root >> strip_tac >>
  drule_all fmp_make_root_layout_seed_correspondence >> strip_tac >>
  drule fmpStepOpaqueTheory.fmp_make_root_layout_used_vars >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  rename1 `fn.fn_blocks = b0::brest` >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  rename1 `blocks = e0::erest` >>
  rename1 `e0.bb_instructions = _ ++ _ ++ etail` >>
  `option_CASE oldpc [] (\i. [i]) = OPTION_TO_LIST oldpc` by
    (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  gvs[] >>
  qpat_assum `e0.bb_instructions = _` (mp_then Any assume_tac fmp_install_root_exact_prefix) >>
  gvs[] >>
  `~MEM runner s.irs_used_vars /\
   s1.irs_used_vars = runner :: s.irs_used_vars` by
    metis_tac[fresh_ir_var_contract] >>
  `ir_supply_inst_ok s1` by metis_tac[fresh_ir_var_inst_ok] >>
  `ir_supply_inst_ok s2` by metis_tac[fmp_make_root_layout_inst_ok] >>
  `fn_entry_label fn = SOME b0.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `~MEM b0.bb_label (MAP (\b. b.bb_label) brest)` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  qexistsl [`infos`, `plan`, `runner`] >>
  simp[callLayoutDefsTheory.OPTION_TO_LIST_def, fn_insts_def,
       Excl "LIST_REL_CONS1"]
  >~ [`~fn_is_context_entry ctx fn`]
  >- (`!entry bs. fmp_install_entry_roots entry FEMPTY bs = bs` by
        simp[fmp_install_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY] >>
      `!v. MEM v s.irs_used_vars ==>
         LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (e0::erest))) <=
         LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (b0::brest)))` by
        (rpt strip_tac >> drule_then irule fmp_lower_blocks_output_count >>
         gvs[] >> strip_tac >> gvs[]) >>
      drule fmp_lower_blocks_correspond >> simp[] >> strip_tac >>
      rename1 `r.inst_outputs = [runner]` >>
      qabbrev_tac `xs = r::OPTION_TO_LIST newpc` >>
      `LENGTH (OPTION_TO_LIST oldpc) <= 1 /\
       LENGTH xs = LENGTH (OPTION_TO_LIST oldpc) + 1 /\ MEM r xs /\
       (!i w. MEM i (OPTION_TO_LIST oldpc) /\ MEM w i.inst_outputs ==>
          ?i'. MEM i' xs /\ MEM w i'.inst_outputs) /\
       (!m v. m < LENGTH xs /\ (EL m xs).inst_opcode <> PHI /\
          MEM (Var v) (EL m xs).inst_operands ==>
          m < LENGTH (OPTION_TO_LIST oldpc) /\
          EL m xs = EL m (OPTION_TO_LIST oldpc)) /\
       (!v. v <> runner ==>
          LENGTH (FILTER (\i. MEM v i.inst_outputs) xs) <=
          LENGTH (FILTER (\i. MEM v i.inst_outputs) (OPTION_TO_LIST oldpc)))` by
        (irule fmp_root_insert_facts >> simp[] >>
         qexistsl [`F`, `newpc`] >> simp[Abbr `xs`]) >>
      qspecl_then [`\j v. MEM ((b0.bb_label,j),v) (fmp_plan_to_alist fn plan)`,
                   `b0.bb_instructions`, `e0.bb_instructions`,
                   `users ++ xs ++ etail`,
                   `users`, `OPTION_TO_LIST oldpc`, `sfx`, `etail`, `xs`, `r`,
                   `runner`] mp_tac fmp_root_block_correspond >>
      BETA_TAC >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                    simp[] >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      simp[fn_insts_blocks_def] >>
      conj_tac
      >- (rpt conj_tac
          >- (qpat_assum `!i w. MEM i b0.bb_instructions /\ _ ==> ?i'. MEM i' (users ++ xs ++ etail) /\ _`
                mp_tac >> simp[Abbr `xs`, DISJ_ASSOC])
          >- (`LENGTH (OPTION_TO_LIST newpc) = LENGTH (OPTION_TO_LIST oldpc)` by
                (qpat_assum `MAP _ (OPTION_TO_LIST newpc) = _`
                   (mp_tac o AP_TERM ``LENGTH : (num # string list) list -> num``) >>
                 simp[]) >>
              pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >>
              rpt strip_tac >>
              qpat_x_assum `!j' v. j' < LENGTH (users ++ xs ++ etail) /\ _ ==> _`
                (qspecl_then [`j'`, `v`] mp_tac) >>
              simp[Abbr `xs`] >>
              pure_rewrite_tac[APPEND_ASSOC_CONS] >>
              simp[] >>
              disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
                (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
              qexists `j` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
              qpat_x_assum `_ \/ MEM _ _ \/ _` strip_assume_tac
              >- simp[]
              >- (disj2_tac >> disj1_tac >> irule fmp_plan_alist_flookup >>
                  metis_tac[]) >>
              disj2_tac >> disj2_tac >> qexists `i'` >> simp[]) >>
          qpat_x_assum `LIST_REL _ brest erest` mp_tac >>
          simp[LIST_REL_EL_EQN] >> strip_tac >> qx_gen_tac `k` >> strip_tac >>
          first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
          `(EL k brest).bb_label <> b0.bb_label` by
            (strip_tac >> qpat_x_assum `~MEM b0.bb_label _` mp_tac >>
             simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
          simp[] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
          qpat_x_assum `!j' v. j' < LENGTH (EL k erest).bb_instructions /\ _ ==> _`
            drule_all >> strip_tac >>
          qexists `j` >> simp[] >> metis_tac[fmp_plan_alist_flookup]) >>
      conj_tac >- (qexists `r` >> simp[]) >>
      rpt strip_tac >>
      `v <> runner` by (strip_tac >> gvs[]) >>
      qpat_x_assum `!v. v <> runner ==> _` drule >> strip_tac >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> strip_tac >>
      gvs[fn_insts_blocks_def, FILTER_APPEND, Abbr `xs`]) >>
  (* In a context entry, the first installation was an identity. *)
  qpat_assum `e0.bb_instructions = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  simp[Excl "LIST_REL_CONS1"] >>
  qpat_x_assum `e0.bb_instructions = _` kall_tac >>
  qpat_x_assum `!a b c d e f. _ ==> fmp_install_root _ _ _ _ = _` kall_tac >>
  (* Allocating literal roots consumes only instruction ids. *)
  `!labs t rm u.
    fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom runner t labs = SOME (rm,u) /\
    ir_supply_inst_ok t ==>
    ir_supply_inst_ok u /\ u.irs_used_vars = t.irs_used_vars /\
    (!lbl. IS_SOME (FLOOKUP rm lbl) <=> MEM lbl labs) /\
    (!lbl r. FLOOKUP rm lbl = SOME r ==>
       r.inst_outputs = [runner] /\ (!v. ~MEM (Var v) r.inst_operands))` by
    (Induct >> simp[Once fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY,
                    AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[] >>
     drule_all fresh_inst_id_contract >> strip_tac >>
     first_x_assum drule_all >> strip_tac >>
     gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `lbl = h` >> gvs[mk_inst_def] >>
     qpat_assum `!l r. FLOOKUP _ l = SOME r ==> _` (drule_then strip_assume_tac) >>
     simp[] >> qpat_x_assum `MEM (Var _) r.inst_operands` mp_tac >> simp[]) >>
  first_x_assum drule_all >> strip_tac >>
  `!v. MEM v s.irs_used_vars ==>
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (e0::erest))) <=
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (b0::brest)))` by
    (rpt strip_tac >> drule_then irule fmp_lower_blocks_output_count >>
     gvs[] >> strip_tac >> gvs[]) >>
  (* The checked walk preserves the absence of parameter instructions. *)
  `EVERY (\bb. FILTER (\i. is_param_opcode i.inst_opcode)
                               bb.bb_instructions = []) (e0::erest)` by
    (`entry_fn_no_params fn` by fs[o1_fn_shape_def, fmpWfDefsTheory.fn_is_context_entry_def] >>
     drule fmp_lower_blocks_every >>
     disch_then (qspec_then `\i. ~is_param_opcode i.inst_opcode` mp_tac) >>
     impl_tac
     >- (conj_tac
         >- (rpt strip_tac >>
             qpat_assum `fmp_lower_inst _ _ _ _ _ = SOME _`
               (mp_then Any irule fmpStepRestrictionClosureTheory.fmp_lower_inst_no_params) >>
             `MEM i (fn_insts fn)` by
               (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >>
                metis_tac[MEM]) >>
             qpat_x_assum `entry_fn_no_params fn` mp_tac >>
             simp[entry_fn_no_params_def, EVERY_MEM] >>
             disch_then irule >> simp[]) >>
         rpt strip_tac >> drule fmpStepRestrictionClosureTheory.fmp_emit_restores_restrictions >>
         simp[EVERY_MEM] >> metis_tac[]) >>
     simp[FILTER_EQ_NIL]) >>
  (* Every selected label belongs to the source, and a touching physical
     entry itself must be selected when root selection succeeds. *)
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `MEM b0.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    (`entry_block fn = SOME b0` by simp[entry_block_def] >>
     drule cfgCorrectnessProofTheory.cfg_analyze_preorder_entry_first_proof >>
     Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> simp[]) >>
  qabbrev_tac `touches = \i. fmp_opcode_needs_fmp i.inst_opcode \/
     case fmp_callee_info infos i of SOME callee => callee.fi_needs_fmp | NONE => F` >>
  `labels <> [] /\ (!lbl. MEM lbl labels ==> MEM lbl (fn_labels fn)) /\
   (EXISTS touches b0.bb_instructions ==> MEM b0.bb_label labels)` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     qabbrev_tac `tbs = FILTER (\bb.
         MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
         EXISTS touches bb.bb_instructions) (b0::brest)` >>
     qabbrev_tac `after = FLAT (MAP (\lbl. SND (dfs_pre_walk (cfg_analyze fn).cfg_succs [] lbl))
         (FLAT (MAP (\bb. cfg_succs_of (cfg_analyze fn) bb.bb_label) tbs)))` >>
     qpat_x_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
     simp[fmp_entry_root_blocks_def, Excl "FILTER", GSYM markerTheory.Abbrev_def] >>
     IF_CASES_TAC
     >- (simp[fn_labels_def] >> strip_tac >> gvs[]) >>
     strip_tac >> gvs[MEM_FILTER] >> conj_tac
     >- (rpt strip_tac >> irule dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels >> simp[]) >>
     strip_tac >> simp[EXISTS_MEM] >> disj1_tac >> qexists `b0` >>
     simp[Abbr `tbs`, MEM_FILTER]) >>
  qabbrev_tac `patch = \bb.
    case FLOOKUP roots bb.bb_label of NONE => bb | SOME r =>
      let xs = bb.bb_instructions in
      let n = if bb.bb_label = b0.bb_label then
                LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs)
              else phi_prefix_length xs in
      bb with bb_instructions := TAKE n xs ++ [r] ++ DROP n xs` >>
  `!bs. fmp_install_entry_roots b0.bb_label roots bs = MAP patch bs` by
    simp[fmp_install_entry_roots_def, Abbr `patch`, LET_THM] >>
  reverse (rpt conj_tac)
  >- (`!bs v. v <> runner ==>
         FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (MAP patch bs)) =
         FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bs)` by
        (Induct >> simp[fn_insts_blocks_def, FILTER_APPEND] >>
         rpt strip_tac >>
         `FILTER (\i. MEM v i.inst_outputs) (patch h).bb_instructions =
          FILTER (\i. MEM v i.inst_outputs) h.bb_instructions` suffices_by simp[] >>
         simp[Abbr `patch`] >> Cases_on `FLOOKUP roots h.bb_label` >> simp[LET_THM] >>
         qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
         qmatch_goalsub_abbrev_tac `TAKE cut h.bb_instructions` >>
         `TAKE cut h.bb_instructions ++ DROP cut h.bb_instructions = h.bb_instructions` by
           simp[] >>
         pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
         simp[FILTER_APPEND]) >>
      rpt strip_tac >> `v <> runner` by (strip_tac >> gvs[]) >> simp[Excl "MAP"])
  >- (`?lbl. MEM lbl labels` by (Cases_on `labels` >> fs[] >> metis_tac[]) >>
      `MEM lbl (fn_labels fn)` by simp[] >>
      `?bb. MEM bb (e0::erest) /\ bb.bb_label = lbl` by
        (`MEM lbl (MAP (\bb. bb.bb_label) (e0::erest))` by
           (drule fmp_lower_blocks_preserves_labels >>
            disch_then (fn th => PURE_REWRITE_TAC [th]) >>
            gvs[fn_labels_def]) >>
         qpat_x_assum `MEM lbl (MAP _ (e0::erest))` mp_tac >>
         simp[MEM_MAP, Excl "MAP", Excl "MEM"] >> strip_tac >>
         qexists `bb` >> simp[]) >>
      `?r. FLOOKUP roots lbl = SOME r` by
        (simp[GSYM optionTheory.IS_SOME_EXISTS]) >>
      qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
      qexists `r` >> simp[fn_insts_blocks_MEM] >> qexists `patch bb` >>
      conj_tac
      >- (simp[GSYM MAP, MEM_MAP] >> metis_tac[MEM]) >>
      simp[Abbr `patch`, LET_THM])
  >- simp[] >>
  (* A runner exception in use-origin is needed only for a touching block. *)
  `!t inst out u m v.
    fmp_lower_inst infos ctx runner t inst = SOME (out,u) /\
    m < LENGTH out /\ (EL m out).inst_opcode <> PHI /\
    MEM (Var v) (EL m out).inst_operands ==>
    (inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands) \/
    (v = runner /\ touches inst) \/
    ?m'. m' < m /\ MEM v (EL m' out).inst_outputs` by
    (qpat_assum `Abbrev (touches = _)` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >> rpt gen_tac >> Cases_on `touches inst`
     >- (simp[] >> metis_tac[fmp_lower_inst_use_position]) >>
     `~fmp_opcode_needs_fmp inst.inst_opcode` by fs[Abbr `touches`] >>
     fs[fmp_opcode_needs_fmp_def] >>
     simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     drule fmp_resolve_invoke_some >> strip_tac >>
     gvs[Abbr `touches`, fmpReclaimDefsTheory.fmp_callee_info_def, fmp_invoke_target_def]) >>
  `!insts k t restores out leftover u.
    fmp_lower_indexed infos ctx runner b0.bb_label k t restores insts =
      SOME (out,leftover,u) ==>
    !j' v. j' < LENGTH out /\ (EL j' out).inst_opcode <> PHI /\
      MEM (Var v) (EL j' out).inst_operands ==>
      ?j. j < LENGTH insts /\
        (!i w. i < j /\ MEM w (EL i insts).inst_outputs ==>
           ?i'. i' < j' /\ MEM w (EL i' out).inst_outputs) /\
        (((EL j insts).inst_opcode <> PHI /\ MEM (Var v) (EL j insts).inst_operands) \/
         MEM ((b0.bb_label,k + j),v) restores \/
         (v = runner /\ EXISTS touches insts) \/
         ?i'. i' < j' /\ MEM v (EL i' out).inst_outputs)` by
    (qpat_assum `!t inst out u m v. _ ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     Induct >- simp[fmp_lower_indexed_def] >>
     simp[fmp_lower_indexed_cons] >> rpt gen_tac >> strip_tac >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     drule fmp_select_point_restores_once >> strip_tac >>
     Cases_on `j' < LENGTH prefix`
     >- (`MEM (EL j' prefix) prefix` by simp[EL_MEM] >>
         drule_all fmp_emit_restores_outputs >> strip_tac >>
         gvs[EL_APPEND_EQN] >> qexists `0` >> simp[]) >>
     Cases_on `j' < LENGTH prefix + LENGTH head`
     >- (`EL j' (prefix ++ head ++ tail) = EL (j' - LENGTH prefix) head` by
           simp[EL_APPEND_EQN] >>
         qabbrev_tac `m = j' - LENGTH prefix` >>
         `m < LENGTH head` by simp[Abbr `m`] >>
         `(EL m head).inst_opcode <> PHI /\ MEM (Var v) (EL m head).inst_operands` by
           metis_tac[] >>
         qpat_assum `!t inst out u m v. _ ==> _` (drule_all_then strip_assume_tac) >>
         qexists `0` >> simp[] >>
         disj2_tac >> disj2_tac >> disj2_tac >>
         qexists `LENGTH prefix + m'` >> simp[EL_APPEND_EQN, Abbr `m`]) >>
     `EL j' (prefix ++ head ++ tail) =
      EL (j' - (LENGTH prefix + LENGTH head)) tail` by simp[EL_APPEND_EQN] >>
     `j' - (LENGTH prefix + LENGTH head) < LENGTH tail` by gvs[] >>
     gvs[] >>
     first_x_assum drule >>
     disch_then (qspecl_then [`j' - (LENGTH prefix + LENGTH head)`, `v`] mp_tac) >>
     simp[] >>
     disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
     qexists `SUC j` >> simp[] >> conj_tac
     >- (Cases >> simp[] >> rpt strip_tac
         >- (drule_all fmp_lower_inst_output_kept >> strip_tac >>
             qpat_x_assum `MEM _ head` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
             rename1 `nn < LENGTH head` >>
             qexists `LENGTH prefix + nn` >> gvs[EL_APPEND_EQN]) >>
         qpat_x_assum `!i w. i < j /\ MEM w _ ==> _` drule_all >>
         disch_then (qx_choose_then `ii` strip_assume_tac) >>
         qexists `ii + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
     qpat_x_assum `_ \/ MEM _ restores \/ _` strip_assume_tac >> gvs[ADD_CLAUSES] >>
     disj2_tac >> disj2_tac >> disj2_tac >>
     qexists `i' + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
  (* Order embedding for an insertion, with inverse at variable uses. *)
  `!pre post r. (!v. ~MEM (Var v) r.inst_operands) ==>
     ?lift. (!i. i < LENGTH (pre ++ post) ==>
                 lift i < LENGTH (pre ++ r::post) /\
                 EL (lift i) (pre ++ r::post) = EL i (pre ++ post)) /\
            (!i j. i < j ==> lift i < lift j) /\
            (!k v. k < LENGTH (pre ++ r::post) /\
                   MEM (Var v) (EL k (pre ++ r::post)).inst_operands ==>
                   ?j. j < LENGTH (pre ++ post) /\ lift j = k)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     qexists `\i. if i < LENGTH pre then i else SUC i` >>
     rpt conj_tac
     >- (rpt strip_tac >> Cases_on `i < LENGTH pre` >> simp[EL_APPEND_EQN] >>
         `SUC i - LENGTH pre = SUC (i - LENGTH pre)` by decide_tac >>
         fs[LENGTH_APPEND] >> decide_tac)
     >- (rpt strip_tac >> simp[] >> IF_CASES_TAC >> IF_CASES_TAC >> decide_tac) >>
     rpt strip_tac >> Cases_on `k < LENGTH pre`
     >- (qexists `k` >> simp[]) >>
     `k <> LENGTH pre` by (strip_tac >> gvs[EL_APPEND_EQN]) >>
     qexists `k - 1` >> fs[LENGTH_APPEND] >> decide_tac) >>
  `!bb. (patch bb).bb_label = bb.bb_label /\
    (?lift. (!i. i < LENGTH bb.bb_instructions ==>
                 lift i < LENGTH (patch bb).bb_instructions /\
                 EL (lift i) (patch bb).bb_instructions = EL i bb.bb_instructions) /\
            (!i j. i < j ==> lift i < lift j) /\
            (!k v. k < LENGTH (patch bb).bb_instructions /\
                   MEM (Var v) (EL k (patch bb).bb_instructions).inst_operands ==>
                   ?j. j < LENGTH bb.bb_instructions /\ lift j = k))` by
    (gen_tac >> Cases_on `FLOOKUP roots bb.bb_label`
     >- (simp[Abbr `patch`] >> qexists `I` >> simp[] >> metis_tac[]) >>
     qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
     simp[Abbr `patch`, LET_THM, Excl "LENGTH_APPEND", Excl "LENGTH_DROP"] >>
     qmatch_goalsub_abbrev_tac `TAKE cut bb.bb_instructions` >>
     qabbrev_tac `pre = TAKE cut bb.bb_instructions` >>
     qabbrev_tac `post = DROP cut bb.bb_instructions` >>
     `pre ++ post = bb.bb_instructions` by simp[Abbr `pre`, Abbr `post`] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >>
     first_x_assum irule >> simp[]) >>
  qabbrev_tac `cor = \bb dst extra.
    dst.bb_label = bb.bb_label /\
    (!i w. MEM i bb.bb_instructions /\ MEM w i.inst_outputs ==>
       ?i'. MEM i' dst.bb_instructions /\ MEM w i'.inst_outputs) /\
    (!k v. k < LENGTH dst.bb_instructions /\
           (EL k dst.bb_instructions).inst_opcode <> PHI /\
           MEM (Var v) (EL k dst.bb_instructions).inst_operands ==>
       ?j. j < LENGTH bb.bb_instructions /\
           (!i w. i < j /\ MEM w (EL i bb.bb_instructions).inst_outputs ==>
              ?i'. i' < k /\ MEM w (EL i' dst.bb_instructions).inst_outputs) /\
           (((EL j bb.bb_instructions).inst_opcode <> PHI /\
             MEM (Var v) (EL j bb.bb_instructions).inst_operands) \/
            extra j v \/ ?i'. i' < k /\ MEM v (EL i' dst.bb_instructions).inst_outputs))` >>
  `!bb mid.
    cor bb mid (\j v. MEM ((bb.bb_label,j),v) (fmp_plan_to_alist fn plan) \/
                   (v = runner /\ (bb.bb_label <> b0.bb_label \/ EXISTS touches bb.bb_instructions))) /\
    (mid.bb_label = b0.bb_label ==> FILTER (\i. is_param_opcode i.inst_opcode)
                                             mid.bb_instructions = []) /\
    (bb.bb_label = b0.bb_label /\ EXISTS touches bb.bb_instructions ==> MEM b0.bb_label labels) ==>
    cor bb (patch mid) (\j v. FLOOKUP plan (bb.bb_label,j) = SOME v \/
                               (v = runner /\ b0.bb_label <> bb.bb_label))` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     rpt gen_tac >> simp[Abbr `cor`] >> strip_tac >>
     qpat_assum `!bb. (patch bb).bb_label = _ /\ _` (qspec_then `mid` strip_assume_tac) >>
     simp[] >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!i w. MEM i bb.bb_instructions /\ _ ==> _` (drule_all_then strip_assume_tac) >>
         qpat_x_assum `MEM _ mid.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         rename1 `n < LENGTH mid.bb_instructions` >>
         qpat_assum `!i. i < LENGTH mid.bb_instructions ==> _` (drule_then strip_assume_tac) >>
         qpat_x_assum `i' = EL n _` SUBST_ALL_TAC >>
         qexists `EL (lift n) (patch mid).bb_instructions` >> simp[EL_MEM]) >>
     rpt strip_tac >>
     qpat_assum `!k v. k < LENGTH (patch mid).bb_instructions /\ _ ==> _`
       (drule_all_then (qx_choose_then `m` strip_assume_tac)) >>
     qpat_assum `!i. i < LENGTH mid.bb_instructions ==> _` (drule_then strip_assume_tac) >>
     `!i w. i < m /\ MEM w (EL i mid.bb_instructions).inst_outputs ==>
             ?i'. i' < k /\ MEM w (EL i' (patch mid).bb_instructions).inst_outputs` by
       (rpt strip_tac >> `i < LENGTH mid.bb_instructions` by decide_tac >>
        qexists `lift i` >> simp[] >>
        qpat_assum `!i j. i < j ==> lift i < lift j` (drule_then strip_assume_tac) >>
        metis_tac[]) >>
     qpat_assum `!k v. k < LENGTH mid.bb_instructions /\ _ ==> _`
       (qspecl_then [`m`, `v`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
     qexists `j` >> rpt conj_tac
     >- simp[]
     >- (rpt strip_tac >> qpat_assum `!i w. i < j /\ _ ==> _`
           (drule_all_then strip_assume_tac) >>
         qpat_assum `!i w. i < m /\ _ ==> _` (drule_all_then ACCEPT_TAC)) >>
     qpat_x_assum `_ \/ (MEM _ (fmp_plan_to_alist fn plan) \/ _) \/ _` strip_assume_tac
     >- simp[]
     >- (disj2_tac >> disj1_tac >> disj1_tac >> irule fmp_plan_alist_flookup >> metis_tac[])
     >- (simp[] >> strip_tac >>
         `mid.bb_label = b0.bb_label` by simp[] >>
         `MEM b0.bb_label labels` by metis_tac[] >>
         `?r. FLOOKUP roots mid.bb_label = SOME r` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
         qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
         `0 < k` by
           (Cases_on `k` >> gvs[Abbr `patch`, LET_THM]) >>
         disj2_tac >> disj2_tac >> qexists `0` >> simp[Abbr `patch`, LET_THM]) >>
     disj2_tac >> disj2_tac >>
     qpat_assum `!i w. i < m /\ _ ==> _` (drule_all_then ACCEPT_TAC)) >>
  `LIST_REL (\bb dst. cor bb dst
       (\j v. FLOOKUP plan (bb.bb_label,j) = SOME v \/
              (v = runner /\ b0.bb_label <> bb.bb_label)))
      (b0::brest) (MAP patch (e0::erest))` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     drule fmp_lower_blocks_correspond >> simp[] >> strip_tac >>
     simp[LIST_REL_MAP2] >> conj_tac
     >- (qpat_assum `!bb mid. cor _ _ _ /\ _ ==> cor _ _ _`
           (qspecl_then [`b0`, `e0`] mp_tac) >>
         impl_tac
         >- (qpat_assum `EVERY _ (e0::erest)`
               (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
             simp[Abbr `cor`] >>
             conj_tac >- first_assum ACCEPT_TAC >>
             `?later u. fmp_lower_indexed infos ctx runner b0.bb_label 0 s3
                (fmp_plan_to_alist fn plan) b0.bb_instructions =
                   SOME (e0.bb_instructions,later,u)` by
               (qpat_x_assum `fmp_lower_blocks _ _ _ _ _ _ = _` mp_tac >>
                simp[Once fmp_lower_blocks_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
                metis_tac[]) >>
             qpat_assum `!insts k t restores out leftover u. _ ==> _`
               (drule_then mp_tac) >> simp[DISJ_ASSOC]) >>
         simp[]) >>
     qpat_x_assum `LIST_REL _ brest erest` mp_tac >>
     simp[LIST_REL_EL_EQN] >> strip_tac >> qx_gen_tac `k` >> strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
     `(EL k brest).bb_label <> b0.bb_label` by
       (strip_tac >> qpat_x_assum `~MEM b0.bb_label _` mp_tac >>
        simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
     qpat_assum `!bb mid. cor _ _ _ /\ _ ==> cor _ _ _` irule >>
     simp[Abbr `cor`] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `!j' v. j' < LENGTH (EL k erest).bb_instructions /\ _ ==> _` mp_tac >>
     simp[DISJ_ASSOC]) >>
  qexistsl [`patch e0`, `MAP patch erest`] >> simp[] >>
  pop_assum mp_tac >> simp[Abbr `cor`, DISJ_ASSOC] >>
  strip_tac >> first_assum ACCEPT_TAC
QED
*)
Theorem fmp_lower_function_correspond[local]:
  fmp_lower_function ctx s fn = SOME (fn',s') /\ o1_fn_shape ctx fn /\
  EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) (fn_insts fn) /\
  ir_supply_inst_ok s ==>
  (?x. fn' = fn with fn_fmp_signature := x) \/
  ?infos plan runner.
    analyze_fmp_reclaims infos ctx fn = SOME plan /\
    ~MEM runner s.irs_used_vars /\
    LIST_REL (\bb bb'. bb'.bb_label = bb.bb_label /\
      (!i w. MEM i bb.bb_instructions /\ MEM w i.inst_outputs ==>
         ?i'. MEM i' bb'.bb_instructions /\ MEM w i'.inst_outputs) /\
      (!j' v. j' < LENGTH bb'.bb_instructions /\
         (EL j' bb'.bb_instructions).inst_opcode <> PHI /\
         MEM (Var v) (EL j' bb'.bb_instructions).inst_operands ==>
         ?j. j < LENGTH bb.bb_instructions /\
           (!i w. i < j /\ MEM w (EL i bb.bb_instructions).inst_outputs ==>
              ?i'. i' < j' /\ MEM w (EL i' bb'.bb_instructions).inst_outputs) /\
           (((EL j bb.bb_instructions).inst_opcode <> PHI /\
             MEM (Var v) (EL j bb.bb_instructions).inst_operands) \/
            FLOOKUP plan (bb.bb_label,j) = SOME v \/
            (v = runner /\ fn_entry_label fn <> SOME bb.bb_label) \/
            ?i'. i' < j' /\ MEM v (EL i' bb'.bb_instructions).inst_outputs)))
      fn.fn_blocks fn'.fn_blocks /\
    fn'.fn_blocks <> [] /\
    (?i. MEM i
       (if fn_is_context_entry ctx fn then fn_insts fn'
        else (HD fn'.fn_blocks).bb_instructions) /\
     MEM runner i.inst_outputs) /\
    !v. MEM v s.irs_used_vars ==>
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn')) <=
      LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn))
Proof
  simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
       AllCaseEqs(), LET_THM] >>
  rpt strip_tac >> gvs[]
  >~ [`fn.fn_fmp_signature = SOME sig`]
  >- (disj1_tac >> qexists `SOME sig` >>
      simp[ir_function_component_equality]) >>
  drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def]
  >- (disj1_tac >> simp[ir_function_component_equality]) >>
  `~info.fi_publishes_fmp` by
    (irule fmp_info_not_publishing >> gvs[fmp_lower_input_def] >>
     metis_tac[]) >>
  gvs[] >> disj2_tac >>
  qpat_x_assum `fmp_signature_syntax_wf _ _` kall_tac >>
  qpat_x_assum `fmp_checked_seal _ _ _ _ = _` kall_tac >>
  rename1 `fmp_make_root_layout ctx fn info runner s1 =
             SOME (FmpRootLayout n root newpc s2)` >>
  `?users oldpc sfx.
     split_fmp_entry fn = SOME (FmpEntryLayout users oldpc sfx)` by
    (fs[fmp_lower_input_def] >> metis_tac[optionTheory.IS_SOME_EXISTS,
                                          fmp_entry_layout_nchotomy]) >>
  drule_all fmp_make_root_layout_prefix >> strip_tac >>
  drule_all fmp_make_root_layout_root >> strip_tac >>
  drule_all fmp_make_root_layout_seed_correspondence >> strip_tac >>
  drule fmpStepOpaqueTheory.fmp_make_root_layout_used_vars >> strip_tac >>
  drule split_fmp_entry_reconstruct >> strip_tac >>
  rename1 `fn.fn_blocks = b0::brest` >>
  drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
  rename1 `blocks = e0::erest` >>
  rename1 `e0.bb_instructions = _ ++ _ ++ etail` >>
  `option_CASE oldpc [] (\i. [i]) = OPTION_TO_LIST oldpc` by
    (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
  gvs[] >>
  qpat_assum `e0.bb_instructions = _` (mp_then Any assume_tac fmp_install_root_exact_prefix) >>
  gvs[] >>
  `~MEM runner s.irs_used_vars /\
   s1.irs_used_vars = runner :: s.irs_used_vars` by
    metis_tac[fresh_ir_var_contract] >>
  `ir_supply_inst_ok s1` by metis_tac[fresh_ir_var_inst_ok] >>
  `ir_supply_inst_ok s2` by metis_tac[fmp_make_root_layout_inst_ok] >>
  `fn_entry_label fn = SOME b0.bb_label` by
    simp[fn_entry_label_def, entry_block_def] >>
  `~MEM b0.bb_label (MAP (\b. b.bb_label) brest)` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  qexistsl [`infos`, `plan`, `runner`] >>
  simp[callLayoutDefsTheory.OPTION_TO_LIST_def, fn_insts_def,
       Excl "LIST_REL_CONS1"]
  >~ [`~fn_is_context_entry ctx fn`]
  >- (`!entry bs. fmp_install_entry_roots entry FEMPTY bs = bs` by
        simp[fmp_install_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY] >>
      `!v. MEM v s.irs_used_vars ==>
         LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (e0::erest))) <=
         LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (b0::brest)))` by
        (rpt strip_tac >> drule_then irule fmp_lower_blocks_output_count >>
         gvs[] >> strip_tac >> gvs[]) >>
      drule fmp_lower_blocks_correspond >> simp[] >> strip_tac >>
      rename1 `r.inst_outputs = [runner]` >>
      qabbrev_tac `xs = r::OPTION_TO_LIST newpc` >>
      `LENGTH (OPTION_TO_LIST oldpc) <= 1 /\
       LENGTH xs = LENGTH (OPTION_TO_LIST oldpc) + 1 /\ MEM r xs /\
       (!i w. MEM i (OPTION_TO_LIST oldpc) /\ MEM w i.inst_outputs ==>
          ?i'. MEM i' xs /\ MEM w i'.inst_outputs) /\
       (!m v. m < LENGTH xs /\ (EL m xs).inst_opcode <> PHI /\
          MEM (Var v) (EL m xs).inst_operands ==>
          m < LENGTH (OPTION_TO_LIST oldpc) /\
          EL m xs = EL m (OPTION_TO_LIST oldpc)) /\
       (!v. v <> runner ==>
          LENGTH (FILTER (\i. MEM v i.inst_outputs) xs) <=
          LENGTH (FILTER (\i. MEM v i.inst_outputs) (OPTION_TO_LIST oldpc)))` by
        (irule fmp_root_insert_facts >> simp[] >>
         qexistsl [`F`, `newpc`] >> simp[Abbr `xs`]) >>
      qspecl_then [`\j v. MEM ((b0.bb_label,j),v) (fmp_plan_to_alist fn plan)`,
                   `b0.bb_instructions`, `e0.bb_instructions`,
                   `users ++ xs ++ etail`,
                   `users`, `OPTION_TO_LIST oldpc`, `sfx`, `etail`, `xs`, `r`,
                   `runner`] mp_tac fmp_root_block_correspond >>
      BETA_TAC >>
      impl_tac >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
                    simp[] >> first_assum ACCEPT_TAC) >>
      strip_tac >>
      simp[fn_insts_blocks_def] >>
      conj_tac
      >- (rpt conj_tac
          >- (qpat_assum `!i w. MEM i b0.bb_instructions /\ _ ==> ?i'. MEM i' (users ++ xs ++ etail) /\ _`
                mp_tac >> simp[Abbr `xs`, DISJ_ASSOC])
          >- (`LENGTH (OPTION_TO_LIST newpc) = LENGTH (OPTION_TO_LIST oldpc)` by
                (qpat_assum `MAP _ (OPTION_TO_LIST newpc) = _`
                   (mp_tac o AP_TERM ``LENGTH : (num # string list) list -> num``) >>
                 simp[]) >>
              pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >>
              rpt strip_tac >>
              qpat_x_assum `!j' v. j' < LENGTH (users ++ xs ++ etail) /\ _ ==> _`
                (qspecl_then [`j'`, `v`] mp_tac) >>
              simp[Abbr `xs`] >>
              pure_rewrite_tac[APPEND_ASSOC_CONS] >>
              simp[] >>
              disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
                (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
              qexists `j` >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
              qpat_x_assum `_ \/ MEM _ _ \/ _` strip_assume_tac
              >- simp[]
              >- (disj2_tac >> disj1_tac >> irule fmp_plan_alist_flookup >>
                  metis_tac[]) >>
              disj2_tac >> disj2_tac >> qexists `i'` >> simp[]) >>
          qpat_x_assum `LIST_REL _ brest erest` mp_tac >>
          simp[LIST_REL_EL_EQN] >> strip_tac >> qx_gen_tac `k` >> strip_tac >>
          first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
          `(EL k brest).bb_label <> b0.bb_label` by
            (strip_tac >> qpat_x_assum `~MEM b0.bb_label _` mp_tac >>
             simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
          simp[] >> conj_tac >- metis_tac[] >> rpt strip_tac >>
          qpat_x_assum `!j' v. j' < LENGTH (EL k erest).bb_instructions /\ _ ==> _`
            drule_all >> strip_tac >>
          qexists `j` >> simp[] >> metis_tac[fmp_plan_alist_flookup]) >>
      conj_tac >- (qexists `r` >> simp[]) >>
      rpt strip_tac >>
      `v <> runner` by (strip_tac >> gvs[]) >>
      qpat_x_assum `!v. v <> runner ==> _` drule >> strip_tac >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> strip_tac >>
      gvs[fn_insts_blocks_def, FILTER_APPEND, Abbr `xs`]) >>
  (* In a context entry, the first installation was an identity. *)
  qpat_assum `e0.bb_instructions = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  simp[Excl "LIST_REL_CONS1"] >>
  qpat_x_assum `e0.bb_instructions = _` kall_tac >>
  qpat_x_assum `!a b c d e f. _ ==> fmp_install_root _ _ _ _ = _` kall_tac >>
  (* Allocating literal roots consumes only instruction ids. *)
  `!labs t rm u.
    fmp_make_entry_roots (cfg_analyze fn) fn.fn_bb_eom runner t labs = SOME (rm,u) /\
    ir_supply_inst_ok t ==>
    ir_supply_inst_ok u /\ u.irs_used_vars = t.irs_used_vars /\
    (!lbl. IS_SOME (FLOOKUP rm lbl) <=> MEM lbl labs) /\
    (!lbl r. FLOOKUP rm lbl = SOME r ==>
       r.inst_outputs = [runner] /\ (!v. ~MEM (Var v) r.inst_operands))` by
    (Induct >> simp[Once fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY,
                    AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[] >>
     drule_all fresh_inst_id_contract >> strip_tac >>
     first_x_assum drule_all >> strip_tac >>
     gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `lbl = h` >> gvs[mk_inst_def] >>
     qpat_assum `!l r. FLOOKUP _ l = SOME r ==> _` (drule_then strip_assume_tac) >>
     simp[] >> qpat_x_assum `MEM (Var _) r.inst_operands` mp_tac >> simp[]) >>
  first_x_assum drule_all >> strip_tac >>
  `!v. MEM v s.irs_used_vars ==>
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (e0::erest))) <=
     LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (b0::brest)))` by
    (rpt strip_tac >> drule_then irule fmp_lower_blocks_output_count >>
     gvs[] >> strip_tac >> gvs[]) >>
  (* The checked walk preserves the absence of parameter instructions. *)
  `EVERY (\bb. FILTER (\i. is_param_opcode i.inst_opcode)
                               bb.bb_instructions = []) (e0::erest)` by
    (`entry_fn_no_params fn` by fs[o1_fn_shape_def, fmpWfDefsTheory.fn_is_context_entry_def] >>
     drule fmp_lower_blocks_every >>
     disch_then (qspec_then `\i. ~is_param_opcode i.inst_opcode` mp_tac) >>
     impl_tac
     >- (conj_tac
         >- (rpt strip_tac >>
             qpat_assum `fmp_lower_inst _ _ _ _ _ = SOME _`
               (mp_then Any irule fmpStepRestrictionClosureTheory.fmp_lower_inst_no_params) >>
             `MEM i (fn_insts fn)` by
               (simp[fn_insts_def, fn_insts_blocks_MEM] >> qexists `bb` >>
                metis_tac[MEM]) >>
             qpat_x_assum `entry_fn_no_params fn` mp_tac >>
             simp[entry_fn_no_params_def, EVERY_MEM] >>
             disch_then irule >> simp[]) >>
         rpt strip_tac >> drule fmpStepRestrictionClosureTheory.fmp_emit_restores_restrictions >>
         simp[EVERY_MEM] >> metis_tac[]) >>
     simp[FILTER_EQ_NIL]) >>
  (* Every selected label belongs to the source, and a touching physical
     entry itself must be selected when root selection succeeds. *)
  `wf_function fn` by fs[o1_fn_shape_def] >>
  `MEM b0.bb_label (cfg_analyze fn).cfg_dfs_pre` by
    (`entry_block fn = SOME b0` by simp[entry_block_def] >>
     drule cfgCorrectnessProofTheory.cfg_analyze_preorder_entry_first_proof >>
     Cases_on `(cfg_analyze fn).cfg_dfs_pre` >> simp[]) >>
  qabbrev_tac `touches = \i. fmp_opcode_needs_fmp i.inst_opcode \/
     case fmp_callee_info infos i of SOME callee => callee.fi_needs_fmp | NONE => F` >>
  `labels <> [] /\ (!lbl. MEM lbl labels ==> MEM lbl (fn_labels fn)) /\
   (EXISTS touches b0.bb_instructions ==> MEM b0.bb_label labels)` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     qabbrev_tac `tbs = FILTER (\bb.
         MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre /\
         EXISTS touches bb.bb_instructions) (b0::brest)` >>
     qabbrev_tac `after = FLAT (MAP (\lbl. SND (dfs_pre_walk (cfg_analyze fn).cfg_succs [] lbl))
         (FLAT (MAP (\bb. cfg_succs_of (cfg_analyze fn) bb.bb_label) tbs)))` >>
     qpat_x_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
     simp[fmp_entry_root_blocks_def, Excl "FILTER", GSYM markerTheory.Abbrev_def] >>
     IF_CASES_TAC
     >- (simp[fn_labels_def] >> strip_tac >> gvs[]) >>
     strip_tac >> gvs[MEM_FILTER] >> conj_tac
     >- (rpt strip_tac >> irule dfAnalyzePropsTheory.cfg_dfs_pre_subset_fn_labels >> simp[]) >>
     strip_tac >> simp[EXISTS_MEM] >> disj1_tac >> qexists `b0` >>
     simp[Abbr `tbs`, MEM_FILTER]) >>
  qabbrev_tac `patch = \bb.
    case FLOOKUP roots bb.bb_label of NONE => bb | SOME r =>
      let xs = bb.bb_instructions in
      let n = if bb.bb_label = b0.bb_label then
                LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs)
              else phi_prefix_length xs in
      bb with bb_instructions := TAKE n xs ++ [r] ++ DROP n xs` >>
  `!bs. fmp_install_entry_roots b0.bb_label roots bs = MAP patch bs` by
    simp[fmp_install_entry_roots_def, Abbr `patch`, LET_THM] >>
  reverse (rpt conj_tac)
  >- (`!bs v. v <> runner ==>
         FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks (MAP patch bs)) =
         FILTER (\i. MEM v i.inst_outputs) (fn_insts_blocks bs)` by
        (Induct >> simp[fn_insts_blocks_def, FILTER_APPEND] >>
         rpt strip_tac >>
         `FILTER (\i. MEM v i.inst_outputs) (patch h).bb_instructions =
          FILTER (\i. MEM v i.inst_outputs) h.bb_instructions` suffices_by simp[] >>
         simp[Abbr `patch`] >> Cases_on `FLOOKUP roots h.bb_label` >> simp[LET_THM] >>
         qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
         qmatch_goalsub_abbrev_tac `TAKE cut h.bb_instructions` >>
         `TAKE cut h.bb_instructions ++ DROP cut h.bb_instructions = h.bb_instructions` by
           simp[] >>
         pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
         simp[FILTER_APPEND]) >>
      rpt strip_tac >> `v <> runner` by (strip_tac >> gvs[]) >> simp[Excl "MAP"])
  >- (`?lbl. MEM lbl labels` by (Cases_on `labels` >> fs[] >> metis_tac[]) >>
      `MEM lbl (fn_labels fn)` by simp[] >>
      `?bb. MEM bb (e0::erest) /\ bb.bb_label = lbl` by
        (`MEM lbl (MAP (\bb. bb.bb_label) (e0::erest))` by
           (drule fmp_lower_blocks_preserves_labels >>
            disch_then (fn th => PURE_REWRITE_TAC [th]) >>
            gvs[fn_labels_def]) >>
         qpat_x_assum `MEM lbl (MAP _ (e0::erest))` mp_tac >>
         simp[MEM_MAP, Excl "MAP", Excl "MEM"] >> strip_tac >>
         qexists `bb` >> simp[]) >>
      `?r. FLOOKUP roots lbl = SOME r` by
        (simp[GSYM optionTheory.IS_SOME_EXISTS]) >>
      qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
      qexists `r` >> simp[fn_insts_blocks_MEM] >> qexists `patch bb` >>
      conj_tac
      >- (simp[GSYM MAP, MEM_MAP] >> metis_tac[MEM]) >>
      simp[Abbr `patch`, LET_THM])
  >- simp[] >>
  (* A runner exception in use-origin is needed only for a touching block. *)
  `!t inst out u m v.
    fmp_lower_inst infos ctx runner t inst = SOME (out,u) /\
    m < LENGTH out /\ (EL m out).inst_opcode <> PHI /\
    MEM (Var v) (EL m out).inst_operands ==>
    (inst.inst_opcode <> PHI /\ MEM (Var v) inst.inst_operands) \/
    (v = runner /\ touches inst) \/
    ?m'. m' < m /\ MEM v (EL m' out).inst_outputs` by
    (qpat_assum `Abbrev (touches = _)` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >> rpt gen_tac >> Cases_on `touches inst`
     >- (simp[] >> metis_tac[fmp_lower_inst_use_position]) >>
     `~fmp_opcode_needs_fmp inst.inst_opcode` by fs[Abbr `touches`] >>
     fs[fmp_opcode_needs_fmp_def] >>
     simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     drule fmp_resolve_invoke_some >> strip_tac >>
     gvs[Abbr `touches`, fmpReclaimDefsTheory.fmp_callee_info_def, fmp_invoke_target_def]) >>
  `!insts k t restores out leftover u.
    fmp_lower_indexed infos ctx runner b0.bb_label k t restores insts =
      SOME (out,leftover,u) ==>
    !j' v. j' < LENGTH out /\ (EL j' out).inst_opcode <> PHI /\
      MEM (Var v) (EL j' out).inst_operands ==>
      ?j. j < LENGTH insts /\
        (!i w. i < j /\ MEM w (EL i insts).inst_outputs ==>
           ?i'. i' < j' /\ MEM w (EL i' out).inst_outputs) /\
        (((EL j insts).inst_opcode <> PHI /\ MEM (Var v) (EL j insts).inst_operands) \/
         MEM ((b0.bb_label,k + j),v) restores \/
         (v = runner /\ EXISTS touches insts) \/
         ?i'. i' < j' /\ MEM v (EL i' out).inst_outputs)` by
    (qpat_assum `!t inst out u m v. _ ==> _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     Induct >- simp[fmp_lower_indexed_def] >>
     simp[fmp_lower_indexed_cons] >> rpt gen_tac >> strip_tac >>
     rpt gen_tac >> strip_tac >> gvs[] >>
     drule fmp_select_point_restores_once >> strip_tac >>
     Cases_on `j' < LENGTH prefix`
     >- (`MEM (EL j' prefix) prefix` by simp[EL_MEM] >>
         drule_all fmp_emit_restores_outputs >> strip_tac >>
         gvs[EL_APPEND_EQN] >> qexists `0` >> simp[]) >>
     Cases_on `j' < LENGTH prefix + LENGTH head`
     >- (`EL j' (prefix ++ head ++ tail) = EL (j' - LENGTH prefix) head` by
           simp[EL_APPEND_EQN] >>
         qabbrev_tac `m = j' - LENGTH prefix` >>
         `m < LENGTH head` by simp[Abbr `m`] >>
         `(EL m head).inst_opcode <> PHI /\ MEM (Var v) (EL m head).inst_operands` by
           metis_tac[] >>
         qpat_assum `!t inst out u m v. _ ==> _` (drule_all_then strip_assume_tac) >>
         qexists `0` >> simp[] >>
         disj2_tac >> disj2_tac >> disj2_tac >>
         qexists `LENGTH prefix + m'` >> simp[EL_APPEND_EQN, Abbr `m`]) >>
     `EL j' (prefix ++ head ++ tail) =
      EL (j' - (LENGTH prefix + LENGTH head)) tail` by simp[EL_APPEND_EQN] >>
     `j' - (LENGTH prefix + LENGTH head) < LENGTH tail` by gvs[] >>
     gvs[] >>
     first_x_assum drule >>
     disch_then (qspecl_then [`j' - (LENGTH prefix + LENGTH head)`, `v`] mp_tac) >>
     simp[] >>
     disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
     qexists `SUC j` >> simp[] >> conj_tac
     >- (Cases >> simp[] >> rpt strip_tac
         >- (drule_all fmp_lower_inst_output_kept >> strip_tac >>
             qpat_x_assum `MEM _ head` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
             rename1 `nn < LENGTH head` >>
             qexists `LENGTH prefix + nn` >> gvs[EL_APPEND_EQN]) >>
         qpat_x_assum `!i w. i < j /\ MEM w _ ==> _` drule_all >>
         disch_then (qx_choose_then `ii` strip_assume_tac) >>
         qexists `ii + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
     qpat_x_assum `_ \/ MEM _ restores \/ _` strip_assume_tac >> gvs[ADD_CLAUSES] >>
     disj2_tac >> disj2_tac >> disj2_tac >>
     qexists `i' + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
  (* Order embedding for an insertion, with inverse at variable uses. *)
  `!pre post r. (!v. ~MEM (Var v) r.inst_operands) ==>
     ?lift. (!i. i < LENGTH (pre ++ post) ==>
                 lift i < LENGTH (pre ++ r::post) /\
                 EL (lift i) (pre ++ r::post) = EL i (pre ++ post)) /\
            (!i j. i < j ==> lift i < lift j) /\
            (!k v. k < LENGTH (pre ++ r::post) /\
                   MEM (Var v) (EL k (pre ++ r::post)).inst_operands ==>
                   ?j. j < LENGTH (pre ++ post) /\ lift j = k)` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     qexists `\i. if i < LENGTH pre then i else SUC i` >>
     rpt conj_tac
     >- (rpt strip_tac >> Cases_on `i < LENGTH pre` >> simp[EL_APPEND_EQN] >>
         `SUC i - LENGTH pre = SUC (i - LENGTH pre)` by decide_tac >>
         fs[LENGTH_APPEND] >> decide_tac)
     >- (rpt strip_tac >> simp[] >> IF_CASES_TAC >> IF_CASES_TAC >> decide_tac) >>
     rpt strip_tac >> Cases_on `k < LENGTH pre`
     >- (qexists `k` >> simp[]) >>
     `k <> LENGTH pre` by (strip_tac >> gvs[EL_APPEND_EQN]) >>
     qexists `k - 1` >> fs[LENGTH_APPEND] >> decide_tac) >>
  `!bb. (patch bb).bb_label = bb.bb_label /\
    (?lift. (!i. i < LENGTH bb.bb_instructions ==>
                 lift i < LENGTH (patch bb).bb_instructions /\
                 EL (lift i) (patch bb).bb_instructions = EL i bb.bb_instructions) /\
            (!i j. i < j ==> lift i < lift j) /\
            (!k v. k < LENGTH (patch bb).bb_instructions /\
                   MEM (Var v) (EL k (patch bb).bb_instructions).inst_operands ==>
                   ?j. j < LENGTH bb.bb_instructions /\ lift j = k))` by
    (gen_tac >> Cases_on `FLOOKUP roots bb.bb_label`
     >- (simp[Abbr `patch`] >> qexists `I` >> simp[] >> metis_tac[]) >>
     qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
     simp[Abbr `patch`, LET_THM, Excl "LENGTH_APPEND", Excl "LENGTH_DROP"] >>
     qmatch_goalsub_abbrev_tac `TAKE cut bb.bb_instructions` >>
     qabbrev_tac `pre = TAKE cut bb.bb_instructions` >>
     qabbrev_tac `post = DROP cut bb.bb_instructions` >>
     `pre ++ post = bb.bb_instructions` by simp[Abbr `pre`, Abbr `post`] >>
     pop_assum (fn th => PURE_ONCE_REWRITE_TAC [GSYM th]) >>
     pure_rewrite_tac[GSYM listTheory.APPEND_ASSOC, APPEND] >>
     first_x_assum irule >> simp[]) >>
  qabbrev_tac `cor = \bb dst extra.
    dst.bb_label = bb.bb_label /\
    (!i w. MEM i bb.bb_instructions /\ MEM w i.inst_outputs ==>
       ?i'. MEM i' dst.bb_instructions /\ MEM w i'.inst_outputs) /\
    (!k v. k < LENGTH dst.bb_instructions /\
           (EL k dst.bb_instructions).inst_opcode <> PHI /\
           MEM (Var v) (EL k dst.bb_instructions).inst_operands ==>
       ?j. j < LENGTH bb.bb_instructions /\
           (!i w. i < j /\ MEM w (EL i bb.bb_instructions).inst_outputs ==>
              ?i'. i' < k /\ MEM w (EL i' dst.bb_instructions).inst_outputs) /\
           (((EL j bb.bb_instructions).inst_opcode <> PHI /\
             MEM (Var v) (EL j bb.bb_instructions).inst_operands) \/
            extra j v \/ ?i'. i' < k /\ MEM v (EL i' dst.bb_instructions).inst_outputs))` >>
  `!bb mid.
    cor bb mid (\j v. MEM ((bb.bb_label,j),v) (fmp_plan_to_alist fn plan) \/
                   (v = runner /\ (bb.bb_label <> b0.bb_label \/ EXISTS touches bb.bb_instructions))) /\
    (mid.bb_label = b0.bb_label ==> FILTER (\i. is_param_opcode i.inst_opcode)
                                             mid.bb_instructions = []) /\
    (bb.bb_label = b0.bb_label /\ EXISTS touches bb.bb_instructions ==> MEM b0.bb_label labels) ==>
    cor bb (patch mid) (\j v. FLOOKUP plan (bb.bb_label,j) = SOME v \/
                               (v = runner /\ b0.bb_label <> bb.bb_label))` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     rpt gen_tac >> simp[Abbr `cor`] >> strip_tac >>
     qpat_assum `!bb. (patch bb).bb_label = _ /\ _` (qspec_then `mid` strip_assume_tac) >>
     simp[] >> conj_tac
     >- (rpt strip_tac >>
         qpat_assum `!i w. MEM i bb.bb_instructions /\ _ ==> _` (drule_all_then strip_assume_tac) >>
         qpat_x_assum `MEM _ mid.bb_instructions` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
         rename1 `n < LENGTH mid.bb_instructions` >>
         qpat_assum `!i. i < LENGTH mid.bb_instructions ==> _` (drule_then strip_assume_tac) >>
         qpat_x_assum `i' = EL n _` SUBST_ALL_TAC >>
         qexists `EL (lift n) (patch mid).bb_instructions` >> simp[EL_MEM]) >>
     rpt strip_tac >>
     qpat_assum `!k v. k < LENGTH (patch mid).bb_instructions /\ _ ==> _`
       (drule_all_then (qx_choose_then `m` strip_assume_tac)) >>
     qpat_assum `!i. i < LENGTH mid.bb_instructions ==> _` (drule_then strip_assume_tac) >>
     `!i w. i < m /\ MEM w (EL i mid.bb_instructions).inst_outputs ==>
             ?i'. i' < k /\ MEM w (EL i' (patch mid).bb_instructions).inst_outputs` by
       (rpt strip_tac >> `i < LENGTH mid.bb_instructions` by decide_tac >>
        qexists `lift i` >> simp[] >>
        qpat_assum `!i j. i < j ==> lift i < lift j` (drule_then strip_assume_tac) >>
        metis_tac[]) >>
     qpat_assum `!k v. k < LENGTH mid.bb_instructions /\ _ ==> _`
       (qspecl_then [`m`, `v`] mp_tac) >>
     impl_tac >- metis_tac[] >>
     disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
       (CONJUNCTS_THEN2 assume_tac assume_tac))) >>
     qexists `j` >> rpt conj_tac
     >- simp[]
     >- (rpt strip_tac >> qpat_assum `!i w. i < j /\ _ ==> _`
           (drule_all_then strip_assume_tac) >>
         qpat_assum `!i w. i < m /\ _ ==> _` (drule_all_then ACCEPT_TAC)) >>
     qpat_x_assum `_ \/ (MEM _ (fmp_plan_to_alist fn plan) \/ _) \/ _` strip_assume_tac
     >- simp[]
     >- (disj2_tac >> disj1_tac >> disj1_tac >> irule fmp_plan_alist_flookup >> metis_tac[])
     >- (simp[] >> strip_tac >>
         `mid.bb_label = b0.bb_label` by simp[] >>
         `MEM b0.bb_label labels` by metis_tac[] >>
         `?r. FLOOKUP roots mid.bb_label = SOME r` by metis_tac[optionTheory.IS_SOME_EXISTS] >>
         qpat_assum `!l r. FLOOKUP roots l = SOME r ==> _` (drule_then strip_assume_tac) >>
         `0 < k` by
           (Cases_on `k` >> gvs[Abbr `patch`, LET_THM]) >>
         disj2_tac >> disj2_tac >> qexists `0` >> simp[Abbr `patch`, LET_THM]) >>
     disj2_tac >> disj2_tac >>
     qpat_assum `!i w. i < m /\ _ ==> _` (drule_all_then ACCEPT_TAC)) >>
  `LIST_REL (\bb dst. cor bb dst
       (\j v. FLOOKUP plan (bb.bb_label,j) = SOME v \/
              (v = runner /\ b0.bb_label <> bb.bb_label)))
      (b0::brest) (MAP patch (e0::erest))` by
    (qpat_x_assum `b0.bb_instructions = _` kall_tac >>
     drule fmp_lower_blocks_correspond >> simp[] >> strip_tac >>
     simp[LIST_REL_MAP2] >> conj_tac
     >- (qpat_assum `!bb mid. cor _ _ _ /\ _ ==> cor _ _ _`
           (qspecl_then [`b0`, `e0`] mp_tac) >>
         impl_tac
         >- (qpat_assum `EVERY _ (e0::erest)`
               (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
             simp[Abbr `cor`] >>
             conj_tac >- first_assum ACCEPT_TAC >>
             `?later u. fmp_lower_indexed infos ctx runner b0.bb_label 0 s3
                (fmp_plan_to_alist fn plan) b0.bb_instructions =
                   SOME (e0.bb_instructions,later,u)` by
               (qpat_x_assum `fmp_lower_blocks _ _ _ _ _ _ = _` mp_tac >>
                simp[Once fmp_lower_blocks_def, AllCaseEqs()] >> strip_tac >> gvs[] >>
                metis_tac[]) >>
             qpat_assum `!insts k t restores out leftover u. _ ==> _`
               (drule_then mp_tac) >> simp[DISJ_ASSOC]) >>
         simp[]) >>
     qpat_x_assum `LIST_REL _ brest erest` mp_tac >>
     simp[LIST_REL_EL_EQN] >> strip_tac >> qx_gen_tac `k` >> strip_tac >>
     first_x_assum (qspec_then `k` mp_tac) >> simp[] >> strip_tac >>
     `(EL k brest).bb_label <> b0.bb_label` by
       (strip_tac >> qpat_x_assum `~MEM b0.bb_label _` mp_tac >>
        simp[MEM_MAP] >> metis_tac[EL_MEM]) >>
     qpat_assum `!bb mid. cor _ _ _ /\ _ ==> cor _ _ _` irule >>
     simp[Abbr `cor`] >> conj_tac >- first_assum ACCEPT_TAC >>
     qpat_x_assum `!j' v. j' < LENGTH (EL k erest).bb_instructions /\ _ ==> _` mp_tac >>
     simp[DISJ_ASSOC]) >>
  qexistsl [`patch e0`, `MAP patch erest`] >> simp[] >>
  pop_assum mp_tac >> simp[Abbr `cor`, DISJ_ASSOC] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

(* ===== Transporting definite assignment ===== *)

Theorem fmp_is_fn_path_cfg_edge[local]:
  fn_cfg_edge g = fn_cfg_edge f ==> !p. is_fn_path g p = is_fn_path f p
Proof
  strip_tac >> Induct >> simp[is_fn_path_def] >>
  gen_tac >> Cases_on `p` >> gvs[is_fn_path_def]
QED

(* A definition at the end of a source block is still there at the end of
   its lowered partner, or in the same earlier block of the path. *)
Theorem fmp_def_on_all_paths_end[local]:
  def_on_all_paths f a NONE v /\ b.bb_label = a.bb_label /\
  (!i w. MEM i a.bb_instructions /\ MEM w i.inst_outputs ==>
     ?i'. MEM i' b.bb_instructions /\ MEM w i'.inst_outputs) /\
  (!p. is_fn_path g p = is_fn_path f p) /\
  fn_entry_label g = fn_entry_label f /\
  (!a i w. MEM a f.fn_blocks /\ MEM i a.bb_instructions /\
     MEM w i.inst_outputs ==>
     ?b i'. MEM b g.fn_blocks /\ b.bb_label = a.bb_label /\
            MEM i' b.bb_instructions /\ MEM w i'.inst_outputs) ==>
  def_on_all_paths g b NONE v
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths f a NONE v` mp_tac >>
  simp[def_on_all_paths_def] >>
  disch_then (qspec_then `path` mp_tac) >> impl_tac >- gvs[] >>
  strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  disj2_tac >>
  `MEM (EL i a.bb_instructions) a.bb_instructions` by simp[EL_MEM] >>
  qpat_x_assum `!i w. MEM i a.bb_instructions /\ _ ==> _` drule_all >>
  strip_tac >> gvs[MEM_EL] >> metis_tac[]
QED

(* A definition before a source occurrence is still before its partner. *)
Theorem fmp_def_on_all_paths_use[local]:
  def_on_all_paths f a (SOME (EL j a.bb_instructions)) v /\
  ALL_DISTINCT a.bb_instructions /\ j < LENGTH a.bb_instructions /\
  j' < LENGTH b.bb_instructions /\ b.bb_label = a.bb_label /\
  (!i w. i < j /\ MEM w (EL i a.bb_instructions).inst_outputs ==>
     ?i'. i' < j' /\ MEM w (EL i' b.bb_instructions).inst_outputs) /\
  (!p. is_fn_path g p = is_fn_path f p) /\
  fn_entry_label g = fn_entry_label f /\
  (!a i w. MEM a f.fn_blocks /\ MEM i a.bb_instructions /\
     MEM w i.inst_outputs ==>
     ?b i'. MEM b g.fn_blocks /\ b.bb_label = a.bb_label /\
            MEM i' b.bb_instructions /\ MEM w i'.inst_outputs) ==>
  def_on_all_paths g b (SOME (EL j' b.bb_instructions)) v
Proof
  strip_tac >> simp[def_on_all_paths_def] >> rpt strip_tac >>
  qpat_x_assum `def_on_all_paths f a _ v` mp_tac >>
  simp[def_on_all_paths_def] >>
  disch_then (qspec_then `path` mp_tac) >> impl_tac >- gvs[] >>
  strip_tac
  >- (disj1_tac >> metis_tac[]) >>
  disj2_tac >>
  rename1 `EL jj a.bb_instructions = EL j a.bb_instructions` >>
  `jj = j` by metis_tac[ALL_DISTINCT_EL_IMP] >>
  qpat_x_assum `jj = j` SUBST_ALL_TAC >>
  qpat_x_assum `!i w. i < j /\ _ ==> _` drule_all >> strip_tac >>
  qexists `i'` >> simp[] >> qexists `j'` >> simp[]
QED

(* The runner is written in the entry block, which every path from the
   entry to another block leaves first. *)
Theorem fmp_runner_def_on_all_paths[local]:
  g.fn_blocks <> [] /\
  (?i. MEM i (HD g.fn_blocks).bb_instructions /\ MEM v i.inst_outputs) /\
  fn_entry_label g <> SOME b.bb_label ==>
  def_on_all_paths g b use v
Proof
  rw[def_on_all_paths_def] >> disj1_tac >>
  qexistsl [`0`, `HD g.fn_blocks`, `i`] >>
  Cases_on `g.fn_blocks` >> gvs[fn_entry_label_def, entry_block_def] >>
  Cases_on `path` >> gvs[] >>
  rename1 `LAST (_ :: ys)` >> Cases_on `ys` >> gvs[]
QED

(* ===== The main theorem ===== *)

fun partner_tac bq nm =
  qpat_assum `LIST_REL _ fn.fn_blocks fn'.fn_blocks` (fn lr =>
    qpat_assum bq (fn th =>
      qx_choose_then nm strip_assume_tac
        (BETA_RULE (MATCH_MP LIST_REL_MEM_IMP_R (CONJ lr th)))));

fun source_partner_tac bq nm =
  qpat_assum `LIST_REL _ fn.fn_blocks fn'.fn_blocks` (fn lr =>
    qpat_assum bq (fn th =>
      qx_choose_then nm strip_assume_tac
        (BETA_RULE (MATCH_MP LIST_REL_MEM_IMP (CONJ lr th)))));

(* TEMPORARILY CHEATED - v0.5.0b3 repin break count
Proof
  strip_tac >>
  drule_all fmp_lower_function_correspond >> strip_tac
  >- gvs[] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (drule_all fmp_lower_function_cfg_edge >> simp[]) >>
  `!x y. fn_cfg_edge fn' x y <=> fn_cfg_edge fn x y` by simp[] >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (drule fmp_lower_function_preserves_entry_label >> simp[]) >>
  `fn_reachable fn' = fn_reachable fn` by
    (drule_all fmp_lower_function_reachable >> simp[]) >>
  `!p. is_fn_path fn' p = is_fn_path fn p` by
    (irule fmp_is_fn_path_cfg_edge >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   fn_inst_ids_distinct fn` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  `!bb inst. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
         MEM inst a.bb_instructions` by
    (rpt strip_tac >> drule fmp_lower_function_phi_location >>
     disch_then (drule_then (qspec_then `bb.bb_label` mp_tac)) >>
     strip_tac >> metis_tac[]) >>
  `!a i w. MEM a fn.fn_blocks /\ MEM i a.bb_instructions /\
     MEM w i.inst_outputs ==>
     ?b i'. MEM b fn'.fn_blocks /\ b.bb_label = a.bb_label /\
            MEM i' b.bb_instructions /\ MEM w i'.inst_outputs` by
    (rpt strip_tac >> source_partner_tac `MEM a fn.fn_blocks` `b` >>
     metis_tac[]) >>
  qpat_x_assum `make_ssa_input_ok fn`
    (strip_assume_tac o REWRITE_RULE [make_ssa_input_ok_def]) >>
  simp[make_ssa_input_ok_def] >> rpt conj_tac
  >- (simp[all_reachable_def] >> rpt strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      qpat_x_assum `all_reachable fn` mp_tac >>
      simp[all_reachable_def] >> metis_tac[])
  >- (simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
      IF_CASES_TAC
      >- (rpt strip_tac >>
          `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
               MEM inst a.bb_instructions` by metis_tac[] >>
          partner_tac `MEM pred_bb fn'.fn_blocks` `pa` >>
          `def_on_all_paths fn pa NONE v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `inst`] mp_tac) >> simp[] >>
             disch_then (qspecl_then [`v`, `pa`] mp_tac) >>
             gvs[]) >>
          drule fmp_def_on_all_paths_end >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `v` >> strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      `ALL_DISTINCT a.bb_instructions` by
        metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct,
                  ALL_DISTINCT_MAP] >>
      qpat_x_assum `MEM inst bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `inst = EL j' bb.bb_instructions` >>
      qpat_x_assum `inst = _` SUBST_ALL_TAC >>
      qpat_x_assum `!j' v. j' < LENGTH bb.bb_instructions /\ _ ==> _`
        (qspecl_then [`j'`, `v`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 assume_tac strip_assume_tac)))
      >- (`def_on_all_paths fn a (SOME (EL j a.bb_instructions)) v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `EL j a.bb_instructions`] mp_tac) >>
             simp[EL_MEM]) >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (drule_all analyze_fmp_reclaims_target_defined >> strip_tac >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (irule fmp_runner_def_on_all_paths >> rpt conj_tac >>
          TRY (first_assum ACCEPT_TAC) >> metis_tac[]) >>
      simp[def_on_all_paths_def] >> rpt strip_tac >> disj2_tac >>
      rename1 `MEM v (EL ii bb.bb_instructions).inst_outputs` >>
      qexists `ii` >> simp[] >> qexists `j'` >> simp[])
  >- (simp[fn_phi_operands_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by
        (simp[inst_ir_vars_def, inst_uses_def] >>
         metis_tac[MEM_phi_pairs_SND_operand_vars]) >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_operands_single_def fn` mp_tac >>
         simp[fn_phi_operands_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_cover_preds_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      qpat_x_assum `fn_phis_cover_preds fn` mp_tac >>
      simp[fn_phis_cover_preds_def] >> metis_tac[])
  >- (simp[fn_phi_outputs_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by simp[inst_ir_vars_def] >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_outputs_single_def fn` mp_tac >>
         simp[fn_phi_outputs_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_non_degenerate_def] >> rpt strip_tac >>
      `?bb. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions` by
        (qpat_x_assum `MEM inst (fn_insts fn')` mp_tac >>
         simp[fn_insts_def, fn_insts_blocks_MEM]) >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM inst (fn_insts fn)` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      qpat_x_assum `fn_phis_non_degenerate fn` mp_tac >>
      simp[fn_phis_non_degenerate_def] >> disch_then drule_all >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
       MEM inst a.bb_instructions` by metis_tac[] >>
  qpat_x_assum `!bb inst. MEM bb fn.fn_blocks /\ _ ==> ALL_DISTINCT _ /\ _`
    (qspecl_then [`a`, `inst`] mp_tac) >>
  simp[] >> metis_tac[]
QED
*)
(* Proof before the SETFMP redraft - scratch break count, repeated tactic timeout in jobs 1997779 and 1997889
Proof
  strip_tac >>
  drule_all fmp_lower_function_correspond >> strip_tac
  >- gvs[] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (drule_all fmp_lower_function_cfg_edge >> simp[]) >>
  `!x y. fn_cfg_edge fn' x y <=> fn_cfg_edge fn x y` by simp[] >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (drule fmp_lower_function_preserves_entry_label >> simp[]) >>
  `fn_reachable fn' = fn_reachable fn` by
    (drule_all fmp_lower_function_reachable >> simp[]) >>
  `!p. is_fn_path fn' p = is_fn_path fn p` by
    (irule fmp_is_fn_path_cfg_edge >> first_assum ACCEPT_TAC) >>
  `wf_function fn /\ ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   fn_inst_ids_distinct fn` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  `!labels cfg ends r t rs u.
     fmp_make_entry_roots cfg ends r t labels = SOME (rs,u) ==>
     (!lbl. IS_SOME (FLOOKUP rs lbl) <=> MEM lbl labels) /\
     (!lbl i. FLOOKUP rs lbl = SOME i ==>
       i.inst_opcode = INITIAL_FMP /\ i.inst_outputs = [r] /\
       !v. ~MEM (Var v) i.inst_operands)` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     Induct >> simp[Once fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY,
                     AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `lbl = h` >> gvs[mk_inst_def] >> metis_tac[]) >>
  `!entry rs bs bb inst.
      (!lbl i. FLOOKUP rs lbl = SOME i ==> i.inst_opcode = INITIAL_FMP) /\
      MEM bb (fmp_install_entry_roots entry rs bs) /\
      MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
      ?b. MEM b bs /\ b.bb_label = bb.bb_label /\ MEM inst b.bb_instructions` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     simp[fmp_install_entry_roots_def, MEM_MAP, PULL_EXISTS, LET_THM] >>
     rpt strip_tac >> gvs[] >> rename1 `MEM mid bs` >> qexists `mid` >>
     Cases_on `FLOOKUP rs mid.bb_label` >> gvs[] >>
     first_x_assum drule >> strip_tac >> gvs[] >>
     FIRST [drule_then ACCEPT_TAC MEM_TAKE, drule_then ACCEPT_TAC MEM_DROP_IMP]) >>
  `!ii p r t info n root pc u walk bs left w dst d.
     fn_is_context_entry ctx fn /\ analyze_fmp_reclaims ii ctx fn = SOME p /\
     fmp_make_root_layout ctx fn info r t = SOME (FmpRootLayout n root pc u) /\
     fmp_lower_blocks ii ctx r walk (fmp_plan_to_alist fn p) fn.fn_blocks =
       SOME (FmpBlocksResult bs left w) /\
     fmp_install_root ctx fn (FmpRootLayout n root pc w) bs = SOME (dst,d) ==>
     dst = bs` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `?users oldpc suffix.
        split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
       (Cases_on `split_fmp_entry fn` >- gvs[fmp_make_root_layout_def] >>
        Cases_on `x` >> simp[]) >>
     drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
     `option_CASE oldpc [] (\i. [i]) = OPTION_TO_LIST oldpc` by
       (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     gvs[fmp_make_root_layout_def] >>
     qpat_assum `entry.bb_instructions = _`
       (mp_then Any assume_tac fmp_install_root_exact_prefix) >>
     gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
     qpat_assum `entry.bb_instructions = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     simp[]) >>
  `!bb inst. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
         MEM inst a.bb_instructions` by
    (qpat_assum `fmp_lower_function ctx s fn = _` mp_tac >>
     qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _` mp_tac >>
     qpat_assum `!entry rs bs bb inst. _ /\ MEM bb (fmp_install_entry_roots entry rs bs) /\ _ ==> _` mp_tac >>
     qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> ntac 3 strip_tac >>
     simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
          AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[] >>
     TRY (qexists `bb` >> simp[] >> NO_TAC) >>
     drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
     TRY (qexists `bb` >> simp[] >> NO_TAC) >>
     TRY (qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots _ _ _ _ _ = _ ==> _`
       (drule_then strip_assume_tac)) >>
     `?mid. MEM mid blocks' /\ mid.bb_label = bb.bb_label /\ MEM inst mid.bb_instructions` by
       (qpat_assum `!entry rs bs bb inst. _ /\ MEM bb (fmp_install_entry_roots _ _ _) /\ _ ==> _`
          (drule_at (Pos (el 2))) >>
        disch_then (qspec_then `inst` mp_tac) >>
        simp[finite_mapTheory.FLOOKUP_EMPTY] >> metis_tac[]) >>
     `?users oldpc suffix.
        split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
       (gvs[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
     `~MEM inst.inst_opcode [PARAM; RETPC_PARAM; INITIAL_FMP; FMP_PARAM]` by simp[] >>
     `?mid. MEM mid blocks /\ mid.bb_label = bb.bb_label /\ MEM inst mid.bb_instructions` by
       (TRY (qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`
               (drule_all_then SUBST_ALL_TAC) >> qexists `mid` >> simp[] >> NO_TAC) >>
        drule_all fmp_install_checked_root_ordinary_location >> metis_tac[]) >>
     `MEM PHI [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     drule_all fmp_lower_blocks_retained_location >> metis_tac[]) >>
  `!a i w. MEM a fn.fn_blocks /\ MEM i a.bb_instructions /\
     MEM w i.inst_outputs ==>
     ?b i'. MEM b fn'.fn_blocks /\ b.bb_label = a.bb_label /\
            MEM i' b.bb_instructions /\ MEM w i'.inst_outputs` by
    (rpt strip_tac >> source_partner_tac `MEM a fn.fn_blocks` `b` >>
     metis_tac[]) >>
  qpat_x_assum `make_ssa_input_ok fn`
    (strip_assume_tac o REWRITE_RULE [make_ssa_input_ok_def]) >>
  simp[make_ssa_input_ok_def] >> rpt conj_tac
  >- (simp[all_reachable_def] >> rpt strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      qpat_x_assum `all_reachable fn` mp_tac >>
      simp[all_reachable_def] >> metis_tac[])
  >- (simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
      IF_CASES_TAC
      >- (rpt strip_tac >>
          `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
               MEM inst a.bb_instructions` by metis_tac[] >>
          partner_tac `MEM pred_bb fn'.fn_blocks` `pa` >>
          `def_on_all_paths fn pa NONE v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `inst`] mp_tac) >> simp[] >>
             disch_then (qspecl_then [`v`, `pa`] mp_tac) >>
             gvs[]) >>
          drule fmp_def_on_all_paths_end >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `v` >> strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      `ALL_DISTINCT a.bb_instructions` by
        metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct,
                  ALL_DISTINCT_MAP] >>
      qpat_x_assum `MEM inst bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `inst = EL j' bb.bb_instructions` >>
      qpat_x_assum `inst = _` SUBST_ALL_TAC >>
      qpat_x_assum `!j' v. j' < LENGTH bb.bb_instructions /\ _ ==> _`
        (qspecl_then [`j'`, `v`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 assume_tac strip_assume_tac)))
      >- (`def_on_all_paths fn a (SOME (EL j a.bb_instructions)) v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `EL j a.bb_instructions`] mp_tac) >>
             simp[EL_MEM]) >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (drule_all analyze_fmp_reclaims_target_defined >> strip_tac >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (Cases_on `fn_is_context_entry ctx fn`
          >- (
            `~MEM v s.irs_used_vars` by simp[] >>
            (* A restore is always a read of a source output. *)
            `!x y. RTC (fn_cfg_edge fn) x y ==>
               ?p. is_fn_path fn p /\ p <> [] /\ HD p = x /\ LAST p = y` by
              (POP_ASSUM_LIST (K ALL_TAC) >>
               ho_match_mp_tac relationTheory.RTC_INDUCT >> conj_tac
               >- (gen_tac >> qexists `[x]` >> simp[is_fn_path_def]) >>
               rpt strip_tac >> Cases_on `p` >> gvs[] >>
               rename1 `fn_cfg_edge fn src head` >>
               qexists `src::head::t` >> gvs[is_fn_path_def]) >>
            `!b k w ii p. MEM b fn.fn_blocks /\
                 analyze_fmp_reclaims ii ctx fn = SOME p /\
                 FLOOKUP p (b.bb_label,k) = SOME w ==> MEM w s.irs_used_vars` by
              (rpt strip_tac >> drule_all analyze_fmp_reclaims_target_defined >> strip_tac >>
               `fn_reachable fn b.bb_label` by fs[all_reachable_def] >>
               gvs[fn_reachable_def] >>
               qpat_assum `!x y. RTC _ x y ==> _` (drule_then strip_assume_tac) >>
               qpat_x_assum `def_on_all_paths fn b _ w` mp_tac >>
               simp[def_on_all_paths_def] >> disch_then (qspec_then `p'` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac
               >- metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved,
                            inst_ir_vars_def, MEM_APPEND] >>
               metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved,
                         inst_ir_vars_def, MEM_APPEND, EL_MEM]) >>
            `!b ii. MEM b fn.fn_blocks /\ MEM ii b.bb_instructions ==>
                 ~MEM (Var v) ii.inst_operands` by
              (rpt strip_tac >> `MEM v (inst_ir_vars ii)` by gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
               metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved]) >>
            `fn_entry_label fn <> SOME bb.bb_label` by simp[] >>
            map_every (fn q => qpat_assum q mp_tac)
              [`MEM bb fn'.fn_blocks`, `j' < LENGTH bb.bb_instructions`,
               `(EL j' bb.bb_instructions).inst_opcode <> PHI`,
               `MEM (Var v) (EL j' bb.bb_instructions).inst_operands`,
               `fn_entry_label fn <> SOME bb.bb_label`,
               `fn_entry_label fn' = fn_entry_label fn`, `!p. is_fn_path fn' p = is_fn_path fn p`,
               `wf_function fn`, `pre_fmp_ops fn`, `fn_is_context_entry ctx fn`,
               `!b ii. MEM b fn.fn_blocks /\ MEM ii b.bb_instructions ==> ~MEM (Var v) ii.inst_operands`,
               `!b k w ii p. _ /\ _ /\ FLOOKUP p (b.bb_label,k) = SOME w ==> MEM w s.irs_used_vars`,
               `~MEM v s.irs_used_vars`,
               `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _`,
               `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`] >>
            qpat_assum `fmp_lower_function ctx s fn = _` mp_tac >>
            POP_ASSUM_LIST (K ALL_TAC) >>
            simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
                 AllCaseEqs(), LET_THM] >> rpt strip_tac >> gvs[] >>
            TRY (qpat_assum `MEM bb fn.fn_blocks` (K ALL_TAC) >>
                 qpat_assum `!b ii. _ /\ _ ==> ~MEM (Var v) ii.inst_operands`
                   (qspecl_then [`bb`, `EL j' bb.bb_instructions`] mp_tac) >>
                 simp[EL_MEM] >> NO_TAC) >>
            drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
            TRY (qpat_assum `MEM bb fn.fn_blocks` (K ALL_TAC) >>
                 qpat_assum `!b ii. _ /\ _ ==> ~MEM (Var v) ii.inst_operands`
                   (qspecl_then [`bb`, `EL j' bb.bb_instructions`] mp_tac) >>
                 simp[EL_MEM] >> NO_TAC) >>
            `~info.fi_publishes_fmp` by
              (irule fmp_info_not_publishing >> gvs[fmp_lower_input_def] >> metis_tac[]) >>
            gvs[] >>
            qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`
              (drule_all_then SUBST_ALL_TAC) >>
            qabbrev_tac `touches = \i. fmp_opcode_needs_fmp i.inst_opcode \/
               case fmp_callee_info infos i of SOME callee => callee.fi_needs_fmp | NONE => F` >>
            `!t src out u m.
               fmp_lower_inst infos ctx runner t src = SOME (out,u) /\
               ~MEM (Var v) src.inst_operands /\
               m < LENGTH out /\ (EL m out).inst_opcode <> PHI /\
               MEM (Var v) (EL m out).inst_operands ==>
               (v = runner /\ touches src) \/
               ?k. k < m /\ MEM v (EL k out).inst_outputs` by
              (qpat_assum `Abbrev (touches = _)` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
               strip_tac >> rpt gen_tac >> Cases_on `touches src`
               >- (simp[] >> metis_tac[fmp_lower_inst_use_position]) >>
               `~fmp_opcode_needs_fmp src.inst_opcode` by fs[Abbr `touches`] >>
               fs[fmp_opcode_needs_fmp_def] >>
               simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
               drule fmp_resolve_invoke_some >> strip_tac >>
               gvs[Abbr `touches`, fmpReclaimDefsTheory.fmp_callee_info_def, fmp_invoke_target_def]) >>
            `!xs (lbl:string) k t rs ys left u.
                fmp_lower_indexed infos ctx runner lbl k t rs xs = SOME (ys,left,u) /\
                EVERY (\i. ~MEM (Var v) i.inst_operands) xs /\ (!p. ~MEM (p,v) rs) ==>
                !m. m < LENGTH ys /\ (EL m ys).inst_opcode <> PHI /\
                    MEM (Var v) (EL m ys).inst_operands ==>
                    (v = runner /\ EXISTS touches xs) \/
                    ?n. n < m /\ MEM v (EL n ys).inst_outputs` by
              (qpat_assum `!t src out u m. fmp_lower_inst _ _ _ _ _ = _ /\ _ ==> _` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
               Induct >- simp[fmp_lower_indexed_def] >>
               simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[] >>
               drule fmp_select_point_restores_once >> strip_tac >>
               Cases_on `m < LENGTH prefix`
               >- (`MEM (EL m prefix) prefix` by simp[EL_MEM] >>
                   drule_all fmp_emit_restores_outputs >> strip_tac >> gvs[EL_APPEND_EQN]) >>
               Cases_on `m < LENGTH prefix + LENGTH head`
               >- (`EL m (prefix ++ head ++ tail) = EL (m - LENGTH prefix) head` by
                     simp[EL_APPEND_EQN] >>
                   qabbrev_tac `n = m - LENGTH prefix` >>
                   `n < LENGTH head` by simp[Abbr `n`] >>
                   `(EL n head).inst_opcode <> PHI /\ MEM (Var v) (EL n head).inst_operands` by
                     metis_tac[] >>
                   qpat_assum `!t src out u m. fmp_lower_inst _ _ _ _ _ = _ /\ _ ==> _`
                     (drule_all_then strip_assume_tac) >> simp[] >>
                   rename1 `MEM v (EL idx head).inst_outputs` >>
                   disj2_tac >> qexists `LENGTH prefix + idx` >> gvs[EL_APPEND_EQN, Abbr `n`]) >>
               `EL m (prefix ++ head ++ tail) =
                EL (m - (LENGTH prefix + LENGTH head)) tail` by simp[EL_APPEND_EQN] >>
               `m - (LENGTH prefix + LENGTH head) < LENGTH tail` by gvs[] >>
               first_x_assum drule >> simp[] >>
               disch_then (qspec_then `m - (LENGTH prefix + LENGTH head)` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac >> simp[] >>
               disj2_tac >> qexists `n + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
            pop_assum $ mk_asm "fresh_indexed" >>
            (* The source block and the inherited restores for each walked block. *)
            `!bbs t rs dst left u mid.
                fmp_lower_blocks infos ctx runner t rs bbs = SOME (FmpBlocksResult dst left u) /\
                MEM mid dst /\ (!p. ~MEM (p,v) rs) ==>
                ?src t0 rs0 left0 u0. MEM src bbs /\ mid.bb_label = src.bb_label /\
                  (!p. ~MEM (p,v) rs0) /\
                  fmp_lower_indexed infos ctx runner src.bb_label 0 t0 rs0 src.bb_instructions =
                    SOME (mid.bb_instructions,left0,u0)` by
              (POP_ASSUM_LIST (K ALL_TAC) >> Induct >>
               simp[Once fmp_lower_blocks_def, AllCaseEqs()] >>
               rpt strip_tac >> gvs[]
               >- (qexistsl [`h`, `t`, `rs`] >> simp[] >> metis_tac[]) >>
               first_x_assum drule >> disch_then (qspec_then `mid` mp_tac) >>
               impl_tac >- (drule fmp_lower_indexed_leftover >> metis_tac[]) >>
               strip_tac >> qexistsl [`src`, `t0`, `rs0`, `left0`, `u0`] >> simp[]) >>
            `!p. ~MEM (p,v) (fmp_plan_to_alist fn plan)` by
              (rpt strip_tac >> gvs[MEM_fmp_plan_to_alist, EXISTS_MEM] >>
               Cases_on `p` >> gvs[] >>
               qpat_assum `!b k w ii p. _ /\ _ /\ FLOOKUP p (b.bb_label,k) = SOME w ==> _`
                 drule_all >> simp[]) >>
            qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _`
              (drule_then strip_assume_tac) >>
            qabbrev_tac `patch = \b. case FLOOKUP roots b.bb_label of
              NONE => b
            | SOME r =>
                let xs = b.bb_instructions in
                let cut = if b.bb_label = THE (fn_entry_label fn) then
                       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs)
                     else phi_prefix_length xs in
                b with bb_instructions := TAKE cut xs ++ [r] ++ DROP cut xs` >>
            `fmp_install_entry_roots (THE (fn_entry_label fn)) roots blocks = MAP patch blocks` by
              simp[fmp_install_entry_roots_def, Abbr `patch`] >>
            `!b. (patch b).bb_label = b.bb_label` by
              (gen_tac >> Cases_on `FLOOKUP roots b.bb_label` >> simp[Abbr `patch`]) >>
            `?mid. MEM mid blocks /\ bb = patch mid` by
              (qpat_x_assum `MEM bb (fmp_install_entry_roots _ _ _)` mp_tac >>
               simp[MEM_MAP] >> strip_tac >> rename1 `MEM mid blocks` >>
               qexists `mid` >> simp[]) >>
            `?src t0 rs0 left0 u0. MEM src fn.fn_blocks /\ mid.bb_label = src.bb_label /\
               (!p. ~MEM (p,v) rs0) /\
               fmp_lower_indexed infos ctx runner src.bb_label 0 t0 rs0 src.bb_instructions =
                 SOME (mid.bb_instructions,left0,u0)` by
              (qpat_assum `!bbs t rs dst left u mid. fmp_lower_blocks _ _ _ _ _ _ = _ /\ _ ==> _`
                 drule_all >> simp[]) >>
            `EVERY (\i. ~MEM (Var v) i.inst_operands) src.bb_instructions` by
              (simp[EVERY_MEM] >> metis_tac[]) >>
            `bb.bb_label = src.bb_label /\ mid.bb_label = bb.bb_label` by metis_tac[] >>
            `?entry. fn_entry_label fn = SOME entry` by
              (Cases_on `fn.fn_blocks`
               >- (qpat_x_assum `MEM src []` mp_tac >> simp[]) >>
               simp[fn_entry_label_def, entry_block_def]) >>
            `(v = runner /\ EXISTS touches src.bb_instructions) \/
               ?k. k < j' /\ MEM v (EL k bb.bb_instructions).inst_outputs` by
              (asm_x "fresh_indexed" drule >> simp[SimpLHS] >> strip_tac >>
               Cases_on `FLOOKUP roots mid.bb_label`
               >- (`bb = mid` by simp[Abbr `patch`] >>
                   qpat_x_assum `bb = patch mid` kall_tac >>
                   qpat_x_assum `bb = mid` SUBST_ALL_TAC >>
                   first_x_assum (qspec_then `j'` mp_tac) >> simp[Abbr `patch`]) >>
               qpat_assum `!lbl i. FLOOKUP roots lbl = SOME i ==> _` (drule_then strip_assume_tac) >>
               `src.bb_label <> entry /\ mid.bb_label <> entry` by metis_tac[] >>
               qabbrev_tac `xs = mid.bb_instructions` >>
               qabbrev_tac `cut = phi_prefix_length xs` >>
               `bb.bb_instructions = TAKE cut xs ++ [x] ++ DROP cut xs` by
                 simp[Abbr `patch`, Abbr `cut`, Abbr `xs`, LET_THM] >>
               `cut <= LENGTH xs` by simp[Abbr `cut`, venomExecProofsTheory.phi_prefix_length_le] >>
               `~(j' < cut)` by
                 (strip_tac >> `EL j' bb.bb_instructions = EL j' xs` by
                    simp[EL_APPEND_EQN, EL_TAKE] >>
                  `j' < phi_prefix_length xs` by simp[Abbr `cut`] >>
                  drule_then assume_tac venomExecProofsTheory.phi_prefix_length_el_phi >> fs[]) >>
               `j' <> cut` by (strip_tac >> gvs[EL_APPEND_EQN]) >>
               `j' - 1 < LENGTH xs /\ EL j' bb.bb_instructions = EL (j' - 1) xs` by
                 (fs[EL_APPEND_EQN, EL_DROP] >> decide_tac) >>
               qpat_assum `!m. m < LENGTH xs /\ _ ==> _`
                 (qspec_then `j' - 1` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac >- simp[] >>
               `(patch mid).bb_instructions = TAKE cut xs ++ [x] ++ DROP cut xs` by
                 (qpat_assum `bb = patch mid` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
                  first_assum ACCEPT_TAC) >>
               disj2_tac >> rename1 `MEM v (EL idx xs).inst_outputs` >>
               Cases_on `idx < cut`
               >- (qexists `idx` >> simp[EL_APPEND_EQN, EL_TAKE]) >>
               qexists `SUC idx` >> simp[EL_APPEND_EQN, EL_DROP]) >>
            TRY (rename1 `MEM v (EL idx bb.bb_instructions).inst_outputs` >>
                 qpat_x_assum `bb = patch mid` kall_tac >>
                 simp[def_on_all_paths_def] >> rpt strip_tac >> disj2_tac >>
                 qexists `idx` >> simp[] >> qexists `j'` >> simp[] >> NO_TAC) >>
            qpat_x_assum `v = runner` SUBST_ALL_TAC >>
            (* A selected non-entry block writes the runner before each use. *)
            `MEM src.bb_label labels ==>
             ?k. k < j' /\ MEM runner (EL k bb.bb_instructions).inst_outputs` by
              (strip_tac >> `?r. FLOOKUP roots mid.bb_label = SOME r` by
                 simp[GSYM optionTheory.IS_SOME_EXISTS] >>
               qpat_assum `!l i. FLOOKUP roots l = SOME i ==> _` (drule_then strip_assume_tac) >>
               `src.bb_label <> entry` by metis_tac[] >>
               qabbrev_tac `xs = mid.bb_instructions` >>
               qabbrev_tac `cut = phi_prefix_length xs` >>
               `bb.bb_instructions = TAKE cut xs ++ [r] ++ DROP cut xs` by
                 simp[Abbr `patch`, Abbr `cut`, Abbr `xs`, LET_THM] >>
               `cut <= LENGTH xs` by simp[Abbr `cut`, venomExecProofsTheory.phi_prefix_length_le] >>
               `EL cut bb.bb_instructions = r` by simp[EL_APPEND_EQN] >>
               `cut < j'` by
                 (CCONTR_TAC >> `j' <= cut` by decide_tac >>
                  Cases_on `j' = cut`
                  >- (qpat_x_assum `MEM (Var runner) (EL j' bb.bb_instructions).inst_operands` mp_tac >>
                      simp[EL_APPEND_EQN]) >>
                  `j' < phi_prefix_length xs` by fs[Abbr `cut`] >>
                  `EL j' bb.bb_instructions = EL j' xs` by simp[EL_APPEND_EQN, EL_TAKE] >>
                  drule_then assume_tac venomExecProofsTheory.phi_prefix_length_el_phi >> fs[]) >>
               qexists `cut` >> simp[]) >>
            `!l. MEM l labels /\ MEM l (fn_labels fn) ==>
              ?db di. MEM db (MAP patch blocks) /\ db.bb_label = l /\
                 MEM di db.bb_instructions /\ MEM runner di.inst_outputs` by
              (rpt strip_tac >>
               `MEM l (MAP (\b. b.bb_label) blocks)` by
                 (drule fmp_lower_blocks_preserves_labels >> simp[GSYM fn_labels_def]) >>
               qpat_x_assum `MEM l (MAP _ blocks)`
                 (strip_assume_tac o BETA_RULE o REWRITE_RULE [MEM_MAP]) >>
               rename1 `MEM mb blocks` >>
               qpat_x_assum `l = mb.bb_label` SUBST_ALL_TAC >>
               `?r. FLOOKUP roots mb.bb_label = SOME r` by
                 simp[GSYM optionTheory.IS_SOME_EXISTS] >>
               qpat_assum `!l i. FLOOKUP roots l = SOME i ==> _` (drule_then strip_assume_tac) >>
               qexistsl [`patch mb`, `r`] >> simp[MEM_MAP] >>
               conj_tac >- (qexists `mb` >> simp[]) >> simp[Abbr `patch`, LET_THM]) >>
            (* Root selection covers a touching endpoint outside after-use,
               and each edge crossing into after-use. *)
            `?b0 rest. fn.fn_blocks = b0::rest /\ entry = b0.bb_label` by
              (Cases_on `fn.fn_blocks`
               >- (qpat_x_assum `MEM src []` mp_tac >> simp[]) >>
               qpat_x_assum `fn_entry_label fn = SOME entry` mp_tac >>
               simp[fn_entry_label_def, entry_block_def]) >>
            qabbrev_tac `dfs = (cfg_analyze fn).cfg_dfs_pre` >>
            qabbrev_tac `succ = cfg_succs_of (cfg_analyze fn)` >>
            qabbrev_tac `tbs = FILTER (\b. MEM b.bb_label dfs /\
                                        EXISTS touches b.bb_instructions) (b0::rest)` >>
            qabbrev_tac `after = FLAT (MAP (\l. SND (dfs_pre_walk (cfg_analyze fn).cfg_succs [] l))
                                        (FLAT (MAP (\b. succ b.bb_label) tbs)))` >>
            `~MEM entry after /\
             (!l. MEM l dfs /\ ~MEM l after /\
                  (EXISTS (\b. b.bb_label = l) tbs \/ EXISTS (\q. MEM q after) (succ l)) ==>
                  MEM l labels)` by
              (map_every (fn q => qpat_assum q mp_tac)
                 [`Abbrev (after = _)`, `Abbrev (tbs = _)`, `Abbrev (succ = _)`,
                  `Abbrev (dfs = _)`, `Abbrev (touches = _)`,
                  `fn.fn_blocks = b0::rest`, `entry = b0.bb_label`] >>
               qpat_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> ntac 8 strip_tac >>
               qpat_x_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
               simp[fmp_entry_root_blocks_def, Excl "FILTER", GSYM markerTheory.Abbrev_def] >>
               Cases_on `MEM b0.bb_label after` >> simp[] >>
               qmatch_goalsub_abbrev_tac `FILTER keep dfs` >>
               rpt strip_tac >>
               `MEM l (FILTER keep dfs)` by simp[Abbr `keep`, MEM_FILTER] >>
               Cases_on `FILTER keep dfs` >> gvs[]) >>
            `!p. is_fn_path fn p /\ p <> [] /\ ~MEM (HD p) after /\ MEM (LAST p) after ==>
              ?k. k < LENGTH p - 1 /\ ~MEM (EL k p) after /\
                  ?q. fn_cfg_edge fn (EL k p) q /\ MEM q after` by
              (POP_ASSUM_LIST (K ALL_TAC) >> ho_match_mp_tac SNOC_INDUCT >> simp[] >>
               gen_tac >> strip_tac >> gen_tac >> Cases_on `p = []` >- simp[] >>
               `HD (SNOC x p) = HD p` by (Cases_on `p` >> gvs[SNOC]) >>
               rpt strip_tac >>
               `is_fn_path fn p /\ fn_cfg_edge fn (LAST p) x` by
                 metis_tac[venomWfPropsTheory.is_fn_path_init, venomWfPropsTheory.is_fn_path_last_edge] >>
               Cases_on `MEM (LAST p) after`
               >- (`~MEM (HD p) after` by metis_tac[] >>
                   first_x_assum drule >> simp[] >> strip_tac >>
                   `k < LENGTH p` by decide_tac >>
                   qexists `k` >> simp[EL_SNOC] >> metis_tac[]) >>
               qexists `PRE (LENGTH p)` >>
               `PRE (LENGTH p) < LENGTH p` by (Cases_on `p` >> gvs[]) >>
               `EL (PRE (LENGTH p)) p = LAST p` by simp[LAST_EL] >>
               simp[EL_SNOC] >> metis_tac[]) >>
            qpat_x_assum `bb = patch mid` kall_tac >>
            simp[def_on_all_paths_def] >> rpt strip_tac >>
            `~MEM (HD path) after` by
              (map_every (fn q => qpat_assum q mp_tac)
                 [`~MEM entry after`, `entry = b0.bb_label`, `b0.bb_label = HD path`] >>
               POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
            `!l. MEM l path ==> MEM l dfs` by
              (rpt strip_tac >>
               `fn_reachable fn (HD path)` by simp[fn_reachable_def] >>
               drule_all venomWfPropsTheory.is_fn_path_all_reachable >> strip_tac >>
               simp[Abbr `dfs`, venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre]) >>
            Cases_on `MEM src.bb_label after`
            >- (`?k. k < LENGTH path - 1 /\ ~MEM (EL k path) after /\
                    ?q. fn_cfg_edge fn (EL k path) q /\ MEM q after` by
                  (qpat_assum `!p. is_fn_path fn p /\ _ ==> ?k. _`
                     (qspec_then `path` mp_tac) >> simp[]) >>
                `MEM (EL k path) dfs` by (first_x_assum irule >> simp[EL_MEM]) >>
                `MEM (EL k path) labels` by
                  (first_x_assum irule >> simp[EXISTS_MEM] >> disj2_tac >> qexists `q` >>
                   simp[Abbr `succ`, venomWfPropsTheory.fn_cfg_edge_succs]) >>
                `MEM (EL k path) (fn_labels fn)` by
                  (qpat_x_assum `fn_cfg_edge fn (EL k path) q` mp_tac >>
                   simp[fn_cfg_edge_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
                qpat_assum `!l. MEM l labels /\ MEM l (fn_labels fn) ==> _`
                  (drule_all_then strip_assume_tac) >>
                disj1_tac >> qexistsl [`k`, `db`, `di`] >> simp[]) >>
            `MEM src.bb_label dfs` by
              (`MEM (LAST path) path` by simp[MEM_LAST_NOT_NIL] >> metis_tac[]) >>
            `MEM src.bb_label labels` by
              (first_x_assum irule >> simp[EXISTS_MEM] >> disj1_tac >>
               qexists `src` >> simp[Abbr `tbs`, MEM_FILTER] >>
               qpat_assum `MEM src fn.fn_blocks` mp_tac >>
               qpat_assum `fn.fn_blocks = b0::rest` (pure_rewrite_tac o single) >>
               simp[]) >>
            qpat_assum `MEM src.bb_label labels ==> _` (drule_then strip_assume_tac) >>
            disj2_tac >> qexists `k` >> simp[] >> qexists `j'` >> simp[]) >>
          irule fmp_runner_def_on_all_paths >> fs[] >> qexists `i` >> simp[])
      >> simp[def_on_all_paths_def] >> rpt strip_tac >> disj2_tac >>
      rename1 `MEM v (EL ii bb.bb_instructions).inst_outputs` >>
      qexists `ii` >> simp[] >> qexists `j'` >> simp[])
  >- (simp[fn_phi_operands_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by
        (simp[inst_ir_vars_def, inst_uses_def] >>
         metis_tac[MEM_phi_pairs_SND_operand_vars]) >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_operands_single_def fn` mp_tac >>
         simp[fn_phi_operands_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_cover_preds_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      qpat_x_assum `fn_phis_cover_preds fn` mp_tac >>
      simp[fn_phis_cover_preds_def] >> metis_tac[])
  >- (simp[fn_phi_outputs_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by simp[inst_ir_vars_def] >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_outputs_single_def fn` mp_tac >>
         simp[fn_phi_outputs_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_non_degenerate_def] >> rpt strip_tac >>
      `?bb. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions` by
        (qpat_x_assum `MEM inst (fn_insts fn')` mp_tac >>
         simp[fn_insts_def, fn_insts_blocks_MEM]) >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM inst (fn_insts fn)` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      qpat_x_assum `fn_phis_non_degenerate fn` mp_tac >>
      simp[fn_phis_non_degenerate_def] >> disch_then drule_all >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
       MEM inst a.bb_instructions` by metis_tac[] >>
  qpat_x_assum `!bb inst. MEM bb fn.fn_blocks /\ _ ==> ALL_DISTINCT _ /\ _`
    (qspecl_then [`a`, `inst`] mp_tac) >>
  simp[] >> metis_tac[]
QED
*)
Theorem fmp_lower_function_make_ssa_input_ok:
  fmp_lower_function ctx s fn = SOME (fn',s') /\ o1_fn_shape ctx fn /\
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) (fn_insts fn) /\
  make_ssa_input_ok fn ==> make_ssa_input_ok fn'
Proof
  strip_tac >>
  drule_all fmp_lower_function_correspond >> strip_tac
  >- gvs[] >>
  `fn_cfg_edge fn' = fn_cfg_edge fn` by
    (drule_all fmp_lower_function_cfg_edge >> simp[]) >>
  `!x y. fn_cfg_edge fn' x y <=> fn_cfg_edge fn x y` by simp[] >>
  `fn_entry_label fn' = fn_entry_label fn` by
    (drule fmp_lower_function_preserves_entry_label >> simp[]) >>
  `fn_reachable fn' = fn_reachable fn` by
    (drule_all fmp_lower_function_reachable >> simp[]) >>
  `!p. is_fn_path fn' p = is_fn_path fn p` by
    (irule fmp_is_fn_path_cfg_edge >> first_assum ACCEPT_TAC) >>
  `wf_function fn /\ ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks) /\
   fn_inst_ids_distinct fn` by
    gvs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
  `!labels cfg ends r t rs u.
     fmp_make_entry_roots cfg ends r t labels = SOME (rs,u) ==>
     (!lbl. IS_SOME (FLOOKUP rs lbl) <=> MEM lbl labels) /\
     (!lbl i. FLOOKUP rs lbl = SOME i ==>
       i.inst_opcode = INITIAL_FMP /\ i.inst_outputs = [r] /\
       !v. ~MEM (Var v) i.inst_operands)` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     Induct >> simp[Once fmp_make_entry_roots_def, finite_mapTheory.FLOOKUP_EMPTY,
                     AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[finite_mapTheory.FLOOKUP_UPDATE] >>
     Cases_on `lbl = h` >> gvs[mk_inst_def] >> metis_tac[]) >>
  `!entry rs bs bb inst.
      (!lbl i. FLOOKUP rs lbl = SOME i ==> i.inst_opcode = INITIAL_FMP) /\
      MEM bb (fmp_install_entry_roots entry rs bs) /\
      MEM inst bb.bb_instructions /\ inst.inst_opcode = PHI ==>
      ?b. MEM b bs /\ b.bb_label = bb.bb_label /\ MEM inst b.bb_instructions` by
    (POP_ASSUM_LIST (K ALL_TAC) >>
     simp[fmp_install_entry_roots_def, MEM_MAP, PULL_EXISTS, LET_THM] >>
     rpt strip_tac >> gvs[] >> rename1 `MEM mid bs` >> qexists `mid` >>
     Cases_on `FLOOKUP rs mid.bb_label` >> gvs[] >>
     first_x_assum drule >> strip_tac >> gvs[] >>
     FIRST [drule_then ACCEPT_TAC MEM_TAKE, drule_then ACCEPT_TAC MEM_DROP_IMP]) >>
  `!ii p r t info n root pc u walk bs left w dst d.
     fn_is_context_entry ctx fn /\ analyze_fmp_reclaims ii ctx fn = SOME p /\
     fmp_make_root_layout ctx fn info r t = SOME (FmpRootLayout n root pc u) /\
     fmp_lower_blocks ii ctx r walk (fmp_plan_to_alist fn p) fn.fn_blocks =
       SOME (FmpBlocksResult bs left w) /\
     fmp_install_root ctx fn (FmpRootLayout n root pc w) bs = SOME (dst,d) ==>
     dst = bs` by
    (POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `?users oldpc suffix.
        split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
       (Cases_on `split_fmp_entry fn` >- gvs[fmp_make_root_layout_def] >>
        Cases_on `x` >> simp[]) >>
     drule_all fmp_lower_blocks_checked_entry_prefix >> strip_tac >>
     `option_CASE oldpc [] (\i. [i]) = OPTION_TO_LIST oldpc` by
       (Cases_on `oldpc` >> simp[callLayoutDefsTheory.OPTION_TO_LIST_def]) >>
     gvs[fmp_make_root_layout_def] >>
     qpat_assum `entry.bb_instructions = _`
       (mp_then Any assume_tac fmp_install_root_exact_prefix) >>
     gvs[callLayoutDefsTheory.OPTION_TO_LIST_def] >>
     qpat_assum `entry.bb_instructions = _` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
     simp[]) >>
  `!bb inst. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions /\
     inst.inst_opcode = PHI ==>
     ?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
         MEM inst a.bb_instructions` by
    (qpat_assum `fmp_lower_function ctx s fn = _` mp_tac >>
     qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _` mp_tac >>
     qpat_assum `!entry rs bs bb inst. _ /\ MEM bb (fmp_install_entry_roots entry rs bs) /\ _ ==> _` mp_tac >>
     qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> ntac 3 strip_tac >>
     simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
          AllCaseEqs(), LET_THM] >>
     rpt strip_tac >> gvs[] >>
     TRY (qexists `bb` >> simp[] >> NO_TAC) >>
     drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
     TRY (qexists `bb` >> simp[] >> NO_TAC) >>
     TRY (qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots _ _ _ _ _ = _ ==> _`
       (drule_then strip_assume_tac)) >>
     `?mid. MEM mid blocks' /\ mid.bb_label = bb.bb_label /\ MEM inst mid.bb_instructions` by
       (qpat_assum `!entry rs bs bb inst. _ /\ MEM bb (fmp_install_entry_roots _ _ _) /\ _ ==> _`
          (drule_at (Pos (el 2))) >>
        disch_then (qspec_then `inst` mp_tac) >>
        simp[finite_mapTheory.FLOOKUP_EMPTY] >> metis_tac[]) >>
     `?users oldpc suffix.
        split_fmp_entry fn = SOME (FmpEntryLayout users oldpc suffix)` by
       (gvs[fmp_make_root_layout_def, AllCaseEqs()] >> metis_tac[]) >>
     `~MEM inst.inst_opcode [PARAM; RETPC_PARAM; INITIAL_FMP; FMP_PARAM]` by simp[] >>
     `?mid. MEM mid blocks /\ mid.bb_label = bb.bb_label /\ MEM inst mid.bb_instructions` by
       (TRY (qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`
               (drule_all_then SUBST_ALL_TAC) >> qexists `mid` >> simp[] >> NO_TAC) >>
        drule_all fmp_install_checked_root_ordinary_location >> metis_tac[]) >>
     `MEM PHI [GAS; PHI; PARAM; RETPC_PARAM; FMP_PARAM]` by simp[] >>
     drule_all fmp_lower_blocks_retained_location >> metis_tac[]) >>
  `!a i w. MEM a fn.fn_blocks /\ MEM i a.bb_instructions /\
     MEM w i.inst_outputs ==>
     ?b i'. MEM b fn'.fn_blocks /\ b.bb_label = a.bb_label /\
            MEM i' b.bb_instructions /\ MEM w i'.inst_outputs` by
    (rpt strip_tac >> source_partner_tac `MEM a fn.fn_blocks` `b` >>
     metis_tac[]) >>
  qpat_x_assum `make_ssa_input_ok fn`
    (strip_assume_tac o REWRITE_RULE [make_ssa_input_ok_def]) >>
  simp[make_ssa_input_ok_def] >> rpt conj_tac
  >- (simp[all_reachable_def] >> rpt strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      qpat_x_assum `all_reachable fn` mp_tac >>
      simp[all_reachable_def] >> metis_tac[])
  >- (simp[fn_defs_reach_uses_def] >> rpt gen_tac >> strip_tac >>
      IF_CASES_TAC
      >- (rpt strip_tac >>
          `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
               MEM inst a.bb_instructions` by metis_tac[] >>
          partner_tac `MEM pred_bb fn'.fn_blocks` `pa` >>
          `def_on_all_paths fn pa NONE v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `inst`] mp_tac) >> simp[] >>
             disch_then (qspecl_then [`v`, `pa`] mp_tac) >>
             gvs[]) >>
          drule fmp_def_on_all_paths_end >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC) >>
      qx_gen_tac `v` >> strip_tac >>
      partner_tac `MEM bb fn'.fn_blocks` `a` >>
      `ALL_DISTINCT a.bb_instructions` by
        metis_tac[venomFnInstsProofsTheory.fn_inst_ids_block_distinct,
                  ALL_DISTINCT_MAP] >>
      qpat_x_assum `MEM inst bb.bb_instructions`
        (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
      rename1 `inst = EL j' bb.bb_instructions` >>
      qpat_x_assum `inst = _` SUBST_ALL_TAC >>
      qpat_x_assum `!j' v. j' < LENGTH bb.bb_instructions /\ _ ==> _`
        (qspecl_then [`j'`, `v`] mp_tac) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `j` (CONJUNCTS_THEN2 assume_tac
        (CONJUNCTS_THEN2 assume_tac strip_assume_tac)))
      >- (`def_on_all_paths fn a (SOME (EL j a.bb_instructions)) v` by
            (qpat_x_assum `fn_defs_reach_uses fn` mp_tac >>
             simp[fn_defs_reach_uses_def] >>
             disch_then (qspecl_then [`a`, `EL j a.bb_instructions`] mp_tac) >>
             simp[EL_MEM]) >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (drule_all analyze_fmp_reclaims_target_defined >> strip_tac >>
          drule fmp_def_on_all_paths_use >> disch_then irule >>
          rpt conj_tac >> first_assum ACCEPT_TAC)
      >- (Cases_on `fn_is_context_entry ctx fn`
          >- (
            `~MEM v s.irs_used_vars` by simp[] >>
            (* A restore is always a read of a source output. *)
            `!x y. RTC (fn_cfg_edge fn) x y ==>
               ?p. is_fn_path fn p /\ p <> [] /\ HD p = x /\ LAST p = y` by
              (POP_ASSUM_LIST (K ALL_TAC) >>
               ho_match_mp_tac relationTheory.RTC_INDUCT >> conj_tac
               >- (gen_tac >> qexists `[x]` >> simp[is_fn_path_def]) >>
               rpt strip_tac >> Cases_on `p` >> gvs[] >>
               rename1 `fn_cfg_edge fn src head` >>
               qexists `src::head::t` >> gvs[is_fn_path_def]) >>
            `!b k w ii p. MEM b fn.fn_blocks /\
                 analyze_fmp_reclaims ii ctx fn = SOME p /\
                 FLOOKUP p (b.bb_label,k) = SOME w ==> MEM w s.irs_used_vars` by
              (rpt strip_tac >> drule_all analyze_fmp_reclaims_target_defined >> strip_tac >>
               `fn_reachable fn b.bb_label` by fs[all_reachable_def] >>
               gvs[fn_reachable_def] >>
               qpat_assum `!x y. RTC _ x y ==> _` (drule_then strip_assume_tac) >>
               qpat_x_assum `def_on_all_paths fn b _ w` mp_tac >>
               simp[def_on_all_paths_def] >> disch_then (qspec_then `p'` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac
               >- metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved,
                            inst_ir_vars_def, MEM_APPEND] >>
               metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved,
                         inst_ir_vars_def, MEM_APPEND, EL_MEM]) >>
            `!b ii. MEM b fn.fn_blocks /\ MEM ii b.bb_instructions ==>
                 ~MEM (Var v) ii.inst_operands` by
              (rpt strip_tac >> `MEM v (inst_ir_vars ii)` by gvs[inst_ir_vars_def, inst_uses_def, MEM_operand_vars_eq_Var] >>
               metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved]) >>
            `fn_entry_label fn <> SOME bb.bb_label` by simp[] >>
            map_every (fn q => qpat_assum q mp_tac)
              [`MEM bb fn'.fn_blocks`, `j' < LENGTH bb.bb_instructions`,
               `(EL j' bb.bb_instructions).inst_opcode <> PHI`,
               `MEM (Var v) (EL j' bb.bb_instructions).inst_operands`,
               `fn_entry_label fn <> SOME bb.bb_label`,
               `fn_entry_label fn' = fn_entry_label fn`, `!p. is_fn_path fn' p = is_fn_path fn p`,
               `wf_function fn`, `fn_is_context_entry ctx fn`,
               `EVERY (\i. ~fmp_opcode_publishes_fmp i.inst_opcode) (fn_insts fn)`,
               `!b ii. MEM b fn.fn_blocks /\ MEM ii b.bb_instructions ==> ~MEM (Var v) ii.inst_operands`,
               `!b k w ii p. _ /\ _ /\ FLOOKUP p (b.bb_label,k) = SOME w ==> MEM w s.irs_used_vars`,
               `~MEM v s.irs_used_vars`,
               `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _`,
               `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`] >>
            qpat_assum `fmp_lower_function ctx s fn = _` mp_tac >>
            POP_ASSUM_LIST (K ALL_TAC) >>
            simp[fmp_lower_function_def, fmp_lower_function_with_info_def,
                 AllCaseEqs(), LET_THM] >> rpt strip_tac >> gvs[] >>
            TRY (qpat_assum `MEM bb fn.fn_blocks` (K ALL_TAC) >>
                 qpat_assum `!b ii. _ /\ _ ==> ~MEM (Var v) ii.inst_operands`
                   (qspecl_then [`bb`, `EL j' bb.bb_instructions`] mp_tac) >>
                 simp[EL_MEM] >> NO_TAC) >>
            drule fmp_checked_seal_some >> strip_tac >> gvs[fmp_seal_def] >>
            TRY (qpat_assum `MEM bb fn.fn_blocks` (K ALL_TAC) >>
                 qpat_assum `!b ii. _ /\ _ ==> ~MEM (Var v) ii.inst_operands`
                   (qspecl_then [`bb`, `EL j' bb.bb_instructions`] mp_tac) >>
                 simp[EL_MEM] >> NO_TAC) >>
            `~info.fi_publishes_fmp` by
              (irule fmp_info_not_publishing >> gvs[fmp_lower_input_def] >> metis_tac[]) >>
            gvs[] >>
            qpat_assum `!ii p r t info n root pc u walk bs left w dst d. _ ==> dst = bs`
              (drule_all_then SUBST_ALL_TAC) >>
            qabbrev_tac `touches = \i. fmp_opcode_needs_fmp i.inst_opcode \/
               case fmp_callee_info infos i of SOME callee => callee.fi_needs_fmp | NONE => F` >>
            `!t src out u m.
               fmp_lower_inst infos ctx runner t src = SOME (out,u) /\
               ~MEM (Var v) src.inst_operands /\
               m < LENGTH out /\ (EL m out).inst_opcode <> PHI /\
               MEM (Var v) (EL m out).inst_operands ==>
               (v = runner /\ touches src) \/
               ?k. k < m /\ MEM v (EL k out).inst_outputs` by
              (qpat_assum `Abbrev (touches = _)` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
               strip_tac >> rpt gen_tac >> Cases_on `touches src`
               >- (simp[] >> metis_tac[fmp_lower_inst_use_position]) >>
               `~fmp_opcode_needs_fmp src.inst_opcode` by fs[Abbr `touches`] >>
               fs[fmp_opcode_needs_fmp_def] >>
               simp[fmp_lower_inst_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
               drule fmp_resolve_invoke_some >> strip_tac >>
               gvs[Abbr `touches`, fmpReclaimDefsTheory.fmp_callee_info_def, fmp_invoke_target_def]) >>
            `!xs (lbl:string) k t rs ys left u.
                fmp_lower_indexed infos ctx runner lbl k t rs xs = SOME (ys,left,u) /\
                EVERY (\i. ~MEM (Var v) i.inst_operands) xs /\ (!p. ~MEM (p,v) rs) ==>
                !m. m < LENGTH ys /\ (EL m ys).inst_opcode <> PHI /\
                    MEM (Var v) (EL m ys).inst_operands ==>
                    (v = runner /\ EXISTS touches xs) \/
                    ?n. n < m /\ MEM v (EL n ys).inst_outputs` by
              (qpat_assum `!t src out u m. fmp_lower_inst _ _ _ _ _ = _ /\ _ ==> _` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
               Induct >- simp[fmp_lower_indexed_def] >>
               simp[fmp_lower_indexed_cons] >> rpt strip_tac >> gvs[] >>
               drule fmp_select_point_restores_once >> strip_tac >>
               Cases_on `m < LENGTH prefix`
               >- (`MEM (EL m prefix) prefix` by simp[EL_MEM] >>
                   drule_all fmp_emit_restores_outputs >> strip_tac >> gvs[EL_APPEND_EQN]) >>
               Cases_on `m < LENGTH prefix + LENGTH head`
               >- (`EL m (prefix ++ head ++ tail) = EL (m - LENGTH prefix) head` by
                     simp[EL_APPEND_EQN] >>
                   qabbrev_tac `n = m - LENGTH prefix` >>
                   `n < LENGTH head` by simp[Abbr `n`] >>
                   `(EL n head).inst_opcode <> PHI /\ MEM (Var v) (EL n head).inst_operands` by
                     metis_tac[] >>
                   qpat_assum `!t src out u m. fmp_lower_inst _ _ _ _ _ = _ /\ _ ==> _`
                     (drule_all_then strip_assume_tac) >> simp[] >>
                   rename1 `MEM v (EL idx head).inst_outputs` >>
                   disj2_tac >> qexists `LENGTH prefix + idx` >> gvs[EL_APPEND_EQN, Abbr `n`]) >>
               `EL m (prefix ++ head ++ tail) =
                EL (m - (LENGTH prefix + LENGTH head)) tail` by simp[EL_APPEND_EQN] >>
               `m - (LENGTH prefix + LENGTH head) < LENGTH tail` by gvs[] >>
               first_x_assum drule >> simp[] >>
               disch_then (qspec_then `m - (LENGTH prefix + LENGTH head)` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac >> simp[] >>
               disj2_tac >> qexists `n + (LENGTH prefix + LENGTH head)` >> simp[EL_APPEND_EQN]) >>
            pop_assum $ mk_asm "fresh_indexed" >>
            (* The source block and the inherited restores for each walked block. *)
            `!bbs t rs dst left u mid.
                fmp_lower_blocks infos ctx runner t rs bbs = SOME (FmpBlocksResult dst left u) /\
                MEM mid dst /\ (!p. ~MEM (p,v) rs) ==>
                ?src t0 rs0 left0 u0. MEM src bbs /\ mid.bb_label = src.bb_label /\
                  (!p. ~MEM (p,v) rs0) /\
                  fmp_lower_indexed infos ctx runner src.bb_label 0 t0 rs0 src.bb_instructions =
                    SOME (mid.bb_instructions,left0,u0)` by
              (POP_ASSUM_LIST (K ALL_TAC) >> Induct >>
               simp[Once fmp_lower_blocks_def, AllCaseEqs()] >>
               rpt strip_tac >> gvs[]
               >- (qexistsl [`h`, `t`, `rs`] >> simp[] >> metis_tac[]) >>
               first_x_assum drule >> disch_then (qspec_then `mid` mp_tac) >>
               impl_tac >- (drule fmp_lower_indexed_leftover >> metis_tac[]) >>
               strip_tac >> qexistsl [`src`, `t0`, `rs0`, `left0`, `u0`] >> simp[]) >>
            `!p. ~MEM (p,v) (fmp_plan_to_alist fn plan)` by
              (rpt strip_tac >> gvs[MEM_fmp_plan_to_alist, EXISTS_MEM] >>
               Cases_on `p` >> gvs[] >>
               qpat_assum `!b k w ii p. _ /\ _ /\ FLOOKUP p (b.bb_label,k) = SOME w ==> _`
                 drule_all >> simp[]) >>
            qpat_assum `!labels cfg ends r t rs u. fmp_make_entry_roots cfg ends r t labels = _ ==> _`
              (drule_then strip_assume_tac) >>
            qabbrev_tac `patch = \b. case FLOOKUP roots b.bb_label of
              NONE => b
            | SOME r =>
                let xs = b.bb_instructions in
                let cut = if b.bb_label = THE (fn_entry_label fn) then
                       LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) xs)
                     else phi_prefix_length xs in
                b with bb_instructions := TAKE cut xs ++ [r] ++ DROP cut xs` >>
            `fmp_install_entry_roots (THE (fn_entry_label fn)) roots blocks = MAP patch blocks` by
              simp[fmp_install_entry_roots_def, Abbr `patch`] >>
            `!b. (patch b).bb_label = b.bb_label` by
              (gen_tac >> Cases_on `FLOOKUP roots b.bb_label` >> simp[Abbr `patch`]) >>
            `?mid. MEM mid blocks /\ bb = patch mid` by
              (qpat_x_assum `MEM bb (fmp_install_entry_roots _ _ _)` mp_tac >>
               simp[MEM_MAP] >> strip_tac >> rename1 `MEM mid blocks` >>
               qexists `mid` >> simp[]) >>
            `?src t0 rs0 left0 u0. MEM src fn.fn_blocks /\ mid.bb_label = src.bb_label /\
               (!p. ~MEM (p,v) rs0) /\
               fmp_lower_indexed infos ctx runner src.bb_label 0 t0 rs0 src.bb_instructions =
                 SOME (mid.bb_instructions,left0,u0)` by
              (qpat_assum `!bbs t rs dst left u mid. fmp_lower_blocks _ _ _ _ _ _ = _ /\ _ ==> _`
                 drule_all >> simp[]) >>
            `EVERY (\i. ~MEM (Var v) i.inst_operands) src.bb_instructions` by
              (simp[EVERY_MEM] >> metis_tac[]) >>
            `bb.bb_label = src.bb_label /\ mid.bb_label = bb.bb_label` by metis_tac[] >>
            `?entry. fn_entry_label fn = SOME entry` by
              (Cases_on `fn.fn_blocks`
               >- (qpat_x_assum `MEM src []` mp_tac >> simp[]) >>
               simp[fn_entry_label_def, entry_block_def]) >>
            `(v = runner /\ EXISTS touches src.bb_instructions) \/
               ?k. k < j' /\ MEM v (EL k bb.bb_instructions).inst_outputs` by
              (asm_x "fresh_indexed" drule >> simp[SimpLHS] >> strip_tac >>
               Cases_on `FLOOKUP roots mid.bb_label`
               >- (`bb = mid` by simp[Abbr `patch`] >>
                   qpat_x_assum `bb = patch mid` kall_tac >>
                   qpat_x_assum `bb = mid` SUBST_ALL_TAC >>
                   first_x_assum (qspec_then `j'` mp_tac) >> simp[Abbr `patch`]) >>
               qpat_assum `!lbl i. FLOOKUP roots lbl = SOME i ==> _` (drule_then strip_assume_tac) >>
               `src.bb_label <> entry /\ mid.bb_label <> entry` by metis_tac[] >>
               qabbrev_tac `xs = mid.bb_instructions` >>
               qabbrev_tac `cut = phi_prefix_length xs` >>
               `bb.bb_instructions = TAKE cut xs ++ [x] ++ DROP cut xs` by
                 simp[Abbr `patch`, Abbr `cut`, Abbr `xs`, LET_THM] >>
               `cut <= LENGTH xs` by simp[Abbr `cut`, venomExecProofsTheory.phi_prefix_length_le] >>
               `~(j' < cut)` by
                 (strip_tac >> `EL j' bb.bb_instructions = EL j' xs` by
                    simp[EL_APPEND_EQN, EL_TAKE] >>
                  `j' < phi_prefix_length xs` by simp[Abbr `cut`] >>
                  drule_then assume_tac venomExecProofsTheory.phi_prefix_length_el_phi >> fs[]) >>
               `j' <> cut` by (strip_tac >> gvs[EL_APPEND_EQN]) >>
               `j' - 1 < LENGTH xs /\ EL j' bb.bb_instructions = EL (j' - 1) xs` by
                 (fs[EL_APPEND_EQN, EL_DROP] >> decide_tac) >>
               qpat_assum `!m. m < LENGTH xs /\ _ ==> _`
                 (qspec_then `j' - 1` mp_tac) >>
               impl_tac >- metis_tac[] >> strip_tac >- simp[] >>
               `(patch mid).bb_instructions = TAKE cut xs ++ [x] ++ DROP cut xs` by
                 (qpat_assum `bb = patch mid` (fn th => PURE_REWRITE_TAC[GSYM th]) >>
                  first_assum ACCEPT_TAC) >>
               disj2_tac >> rename1 `MEM v (EL idx xs).inst_outputs` >>
               Cases_on `idx < cut`
               >- (qexists `idx` >> simp[EL_APPEND_EQN, EL_TAKE]) >>
               qexists `SUC idx` >> simp[EL_APPEND_EQN, EL_DROP]) >>
            TRY (rename1 `MEM v (EL idx bb.bb_instructions).inst_outputs` >>
                 qpat_x_assum `bb = patch mid` kall_tac >>
                 simp[def_on_all_paths_def] >> rpt strip_tac >> disj2_tac >>
                 qexists `idx` >> simp[] >> qexists `j'` >> simp[] >> NO_TAC) >>
            qpat_x_assum `v = runner` SUBST_ALL_TAC >>
            (* A selected non-entry block writes the runner before each use. *)
            `MEM src.bb_label labels ==>
             ?k. k < j' /\ MEM runner (EL k bb.bb_instructions).inst_outputs` by
              (strip_tac >> `?r. FLOOKUP roots mid.bb_label = SOME r` by
                 simp[GSYM optionTheory.IS_SOME_EXISTS] >>
               qpat_assum `!l i. FLOOKUP roots l = SOME i ==> _` (drule_then strip_assume_tac) >>
               `src.bb_label <> entry` by metis_tac[] >>
               qabbrev_tac `xs = mid.bb_instructions` >>
               qabbrev_tac `cut = phi_prefix_length xs` >>
               `bb.bb_instructions = TAKE cut xs ++ [r] ++ DROP cut xs` by
                 simp[Abbr `patch`, Abbr `cut`, Abbr `xs`, LET_THM] >>
               `cut <= LENGTH xs` by simp[Abbr `cut`, venomExecProofsTheory.phi_prefix_length_le] >>
               `EL cut bb.bb_instructions = r` by simp[EL_APPEND_EQN] >>
               `cut < j'` by
                 (CCONTR_TAC >> `j' <= cut` by decide_tac >>
                  Cases_on `j' = cut`
                  >- (qpat_x_assum `MEM (Var runner) (EL j' bb.bb_instructions).inst_operands` mp_tac >>
                      simp[EL_APPEND_EQN]) >>
                  `j' < phi_prefix_length xs` by fs[Abbr `cut`] >>
                  `EL j' bb.bb_instructions = EL j' xs` by simp[EL_APPEND_EQN, EL_TAKE] >>
                  drule_then assume_tac venomExecProofsTheory.phi_prefix_length_el_phi >> fs[]) >>
               qexists `cut` >> simp[]) >>
            `!l. MEM l labels /\ MEM l (fn_labels fn) ==>
              ?db di. MEM db (MAP patch blocks) /\ db.bb_label = l /\
                 MEM di db.bb_instructions /\ MEM runner di.inst_outputs` by
              (rpt strip_tac >>
               `MEM l (MAP (\b. b.bb_label) blocks)` by
                 (drule fmp_lower_blocks_preserves_labels >> simp[GSYM fn_labels_def]) >>
               qpat_x_assum `MEM l (MAP _ blocks)`
                 (strip_assume_tac o BETA_RULE o REWRITE_RULE [MEM_MAP]) >>
               rename1 `MEM mb blocks` >>
               qpat_x_assum `l = mb.bb_label` SUBST_ALL_TAC >>
               `?r. FLOOKUP roots mb.bb_label = SOME r` by
                 simp[GSYM optionTheory.IS_SOME_EXISTS] >>
               qpat_assum `!l i. FLOOKUP roots l = SOME i ==> _` (drule_then strip_assume_tac) >>
               qexistsl [`patch mb`, `r`] >> simp[MEM_MAP] >>
               conj_tac >- (qexists `mb` >> simp[]) >> simp[Abbr `patch`, LET_THM]) >>
            (* Root selection covers a touching endpoint outside after-use,
               and each edge crossing into after-use. *)
            `?b0 rest. fn.fn_blocks = b0::rest /\ entry = b0.bb_label` by
              (Cases_on `fn.fn_blocks`
               >- (qpat_x_assum `MEM src []` mp_tac >> simp[]) >>
               qpat_x_assum `fn_entry_label fn = SOME entry` mp_tac >>
               simp[fn_entry_label_def, entry_block_def]) >>
            qabbrev_tac `dfs = (cfg_analyze fn).cfg_dfs_pre` >>
            qabbrev_tac `succ = cfg_succs_of (cfg_analyze fn)` >>
            qabbrev_tac `tbs = FILTER (\b. MEM b.bb_label dfs /\
                                        EXISTS touches b.bb_instructions) (b0::rest)` >>
            qabbrev_tac `after = FLAT (MAP (\l. SND (dfs_pre_walk (cfg_analyze fn).cfg_succs [] l))
                                        (FLAT (MAP (\b. succ b.bb_label) tbs)))` >>
            `~MEM entry after /\
             (!l. MEM l dfs /\ ~MEM l after /\
                  (EXISTS (\b. b.bb_label = l) tbs \/ EXISTS (\q. MEM q after) (succ l)) ==>
                  MEM l labels)` by
              (map_every (fn q => qpat_assum q mp_tac)
                 [`Abbrev (after = _)`, `Abbrev (tbs = _)`, `Abbrev (succ = _)`,
                  `Abbrev (dfs = _)`, `Abbrev (touches = _)`,
                  `fn.fn_blocks = b0::rest`, `entry = b0.bb_label`] >>
               qpat_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> ntac 8 strip_tac >>
               qpat_x_assum `fmp_entry_root_blocks infos fn = SOME labels` mp_tac >>
               simp[fmp_entry_root_blocks_def, Excl "FILTER", GSYM markerTheory.Abbrev_def] >>
               Cases_on `MEM b0.bb_label after` >> simp[] >>
               qmatch_goalsub_abbrev_tac `FILTER keep dfs` >>
               rpt strip_tac >>
               `MEM l (FILTER keep dfs)` by simp[Abbr `keep`, MEM_FILTER] >>
               Cases_on `FILTER keep dfs` >> gvs[]) >>
            `!p. is_fn_path fn p /\ p <> [] /\ ~MEM (HD p) after /\ MEM (LAST p) after ==>
              ?k. k < LENGTH p - 1 /\ ~MEM (EL k p) after /\
                  ?q. fn_cfg_edge fn (EL k p) q /\ MEM q after` by
              (POP_ASSUM_LIST (K ALL_TAC) >> ho_match_mp_tac SNOC_INDUCT >> simp[] >>
               gen_tac >> strip_tac >> gen_tac >> Cases_on `p = []` >- simp[] >>
               `HD (SNOC x p) = HD p` by (Cases_on `p` >> gvs[SNOC]) >>
               rpt strip_tac >>
               `is_fn_path fn p /\ fn_cfg_edge fn (LAST p) x` by
                 metis_tac[venomWfPropsTheory.is_fn_path_init, venomWfPropsTheory.is_fn_path_last_edge] >>
               Cases_on `MEM (LAST p) after`
               >- (`~MEM (HD p) after` by metis_tac[] >>
                   first_x_assum drule >> simp[] >> strip_tac >>
                   `k < LENGTH p` by decide_tac >>
                   qexists `k` >> simp[EL_SNOC] >> metis_tac[]) >>
               qexists `PRE (LENGTH p)` >>
               `PRE (LENGTH p) < LENGTH p` by (Cases_on `p` >> gvs[]) >>
               `EL (PRE (LENGTH p)) p = LAST p` by simp[LAST_EL] >>
               simp[EL_SNOC] >> metis_tac[]) >>
            qpat_x_assum `bb = patch mid` kall_tac >>
            simp[def_on_all_paths_def] >> rpt strip_tac >>
            `~MEM (HD path) after` by
              (map_every (fn q => qpat_assum q mp_tac)
                 [`~MEM entry after`, `entry = b0.bb_label`, `b0.bb_label = HD path`] >>
               POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
            `!l. MEM l path ==> MEM l dfs` by
              (rpt strip_tac >>
               `fn_reachable fn (HD path)` by simp[fn_reachable_def] >>
               drule_all venomWfPropsTheory.is_fn_path_all_reachable >> strip_tac >>
               simp[Abbr `dfs`, venomWfPropsTheory.fn_reachable_in_cfg_dfs_pre]) >>
            Cases_on `MEM src.bb_label after`
            >- (`?k. k < LENGTH path - 1 /\ ~MEM (EL k path) after /\
                    ?q. fn_cfg_edge fn (EL k path) q /\ MEM q after` by
                  (qpat_assum `!p. is_fn_path fn p /\ _ ==> ?k. _`
                     (qspec_then `path` mp_tac) >> simp[]) >>
                `MEM (EL k path) dfs` by (first_x_assum irule >> simp[EL_MEM]) >>
                `MEM (EL k path) labels` by
                  (first_x_assum irule >> simp[EXISTS_MEM] >> disj2_tac >> qexists `q` >>
                   simp[Abbr `succ`, venomWfPropsTheory.fn_cfg_edge_succs]) >>
                `MEM (EL k path) (fn_labels fn)` by
                  (qpat_x_assum `fn_cfg_edge fn (EL k path) q` mp_tac >>
                   simp[fn_cfg_edge_def, fn_labels_def, MEM_MAP] >> metis_tac[]) >>
                qpat_assum `!l. MEM l labels /\ MEM l (fn_labels fn) ==> _`
                  (drule_all_then strip_assume_tac) >>
                disj1_tac >> qexistsl [`k`, `db`, `di`] >> simp[]) >>
            `MEM src.bb_label dfs` by
              (`MEM (LAST path) path` by simp[MEM_LAST_NOT_NIL] >> metis_tac[]) >>
            `MEM src.bb_label labels` by
              (first_x_assum irule >> simp[EXISTS_MEM] >> disj1_tac >>
               qexists `src` >> simp[Abbr `tbs`, MEM_FILTER] >>
               qpat_assum `MEM src fn.fn_blocks` mp_tac >>
               qpat_assum `fn.fn_blocks = b0::rest` (pure_rewrite_tac o single) >>
               simp[]) >>
            qpat_assum `MEM src.bb_label labels ==> _` (drule_then strip_assume_tac) >>
            disj2_tac >> qexists `k` >> simp[] >> qexists `j'` >> simp[]) >>
          irule fmp_runner_def_on_all_paths >> fs[] >> qexists `i` >> simp[])
      >> simp[def_on_all_paths_def] >> rpt strip_tac >> disj2_tac >>
      rename1 `MEM v (EL ii bb.bb_instructions).inst_outputs` >>
      qexists `ii` >> simp[] >> qexists `j'` >> simp[])
  >- (simp[fn_phi_operands_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by
        (simp[inst_ir_vars_def, inst_uses_def] >>
         metis_tac[MEM_phi_pairs_SND_operand_vars]) >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_operands_single_def fn` mp_tac >>
         simp[fn_phi_operands_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_cover_preds_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      qpat_x_assum `fn_phis_cover_preds fn` mp_tac >>
      simp[fn_phis_cover_preds_def] >> metis_tac[])
  >- (simp[fn_phi_outputs_single_def_def] >> rpt strip_tac >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM v (inst_ir_vars inst)` by simp[inst_ir_vars_def] >>
      `MEM v s.irs_used_vars` by metis_tac[lowerDloadMakeSsaInputTheory.lower_dload_source_var_reserved] >>
      `LENGTH (FILTER (\i. MEM v i.inst_outputs) (fn_insts fn)) <= 1` by
        (qpat_x_assum `fn_phi_outputs_single_def fn` mp_tac >>
         simp[fn_phi_outputs_single_def_def] >> metis_tac[]) >>
      qpat_x_assum `!v. MEM v s.irs_used_vars ==> _` drule >> decide_tac)
  >- (simp[fn_phis_non_degenerate_def] >> rpt strip_tac >>
      `?bb. MEM bb fn'.fn_blocks /\ MEM inst bb.bb_instructions` by
        (qpat_x_assum `MEM inst (fn_insts fn')` mp_tac >>
         simp[fn_insts_def, fn_insts_blocks_MEM]) >>
      `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
           MEM inst a.bb_instructions` by metis_tac[] >>
      `MEM inst (fn_insts fn)` by
        (simp[fn_insts_def, fn_insts_blocks_MEM] >> metis_tac[]) >>
      qpat_x_assum `fn_phis_non_degenerate fn` mp_tac >>
      simp[fn_phis_non_degenerate_def] >> disch_then drule_all >> simp[]) >>
  rpt gen_tac >> strip_tac >>
  `?a. MEM a fn.fn_blocks /\ a.bb_label = bb.bb_label /\
       MEM inst a.bb_instructions` by metis_tac[] >>
  qpat_x_assum `!bb inst. MEM bb fn.fn_blocks /\ _ ==> ALL_DISTINCT _ /\ _`
    (qspecl_then [`a`, `inst`] mp_tac) >>
  simp[] >> metis_tac[]
QED
