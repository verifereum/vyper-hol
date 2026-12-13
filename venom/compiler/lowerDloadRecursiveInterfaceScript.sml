Theory lowerDloadRecursiveInterface
Ancestors
  lowerDloadProjectedReachability lowerDloadNormalData lowerDloadReachability
  lowerDloadConfiguredScratch lowerDloadCoverageReserve
  lowerDloadCoverageLoad lowerDloadCallNormalSetup lowerDloadCallNormalEntry
  lowerDloadRevertSuffix lowerDloadPhaseBoundary
  lowerDloadSavedGeometry lowerDloadReturnRestore
  lowerDloadNormalJump lowerDloadNormalEntry lowerDloadReachableJump
  o1LowerDloadEntryFetch o1LowerDloadJointEntry lowerDloadNonhalted
  lowerDloadConfiguredSelection lowerDloadCoverageBytes lowerDloadResidualNonmemory
  lowerDloadControlPosition lowerDloadOwnership lowerDloadDefs
  lowerDloadCoverageAlloca lowerDloadNormalLive lowerDloadReachableFloor
  lowerDloadConfiguredSuccessor lowerDloadOrdinaryNext lowerDloadExternalNext
  lowerDloadNormalDalloca
  lowerDloadSourceInterface venomInstProps lowerDloadRequestObservation
  lowerDloadCoverageInvariant lowerDloadSharedState lowerDloadExternalInputs
  lowerDloadSafetyLocations
  lowerDloadIndexedStageEntry lowerDloadTopEntryControl ctxLookupAgreeHelpers
  contextCodegenRel venomExecSemantics venomInst venomExecProofs venomWf
  ptrDiscipline list rich_list finite_map pred_set words o1ContractSimplifyCfg


Triviality ld_recursive_decode_cut:
  o1_ctx_shape CS /\ mem_inv dload_headroom_ok CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
  callee_first names CS.ctx_functions /\ ld_stack_origin vs0 CS stk fn s0 /\
  LIST_REL (\A g. FINITE A /\
    CARD A <= LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)))
    (A::suspended) (fn::MAP (\f. f.cf_fn) stk) /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  ld_normal_data CS fn (set (fn_ir_vars fn))
    {v | MEM v (fn_ir_vars fn) /\ ~retpc_var fn v} lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs0 CS stack PG G tn fn i s /\ decode_stop G tn fn s /\
  (!v x. FLOOKUP (ld_erase AG) v = SOME x ==> FLOOKUP G v = SOME x) /\
  (!v. FLOOKUP (ld_erase AG) v = NONE ==>
    FLOOKUP G v = NONE \/ ?b z. FLOOKUP G v = SOME (b,z) /\
      dyn_floor CS vs0 <= b /\ b + z < dimword (:256)) /\
  active_inst fn i s /\ fn_pass_step rpolicy (CFP_Simple VP_LowerDload) observed fa fn out /\
  lower_dload_blocks_supply fa bpre = (qpre,a0) /\
  lower_dload_block_supply a0 bb = (gb,a3) /\
  lower_dload_insts_supply a0 pre = (p,a1) /\
  lower_dload_inst_supply a1 i = (code,a2) /\
  bb.bb_instructions = pre ++ i::post /\ gb.bb_instructions = p ++ code ++ tail /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  s.vs_inst_idx = LENGTH pre /\ t.vs_inst_idx = LENGTH p ==>
  code = [i] /\ get_instruction gb t.vs_inst_idx = SOME i /\ decode_abort_prefix_at gb t
Proof
  strip_tac >>
  `dload_headroom_ok CS fn i s` by
    (drule_all lowerDloadObservationBoundsTheory.ld_annotated_headroom >> simp[]) >>
  `ld_alloc_account keys d A s t /\ d = 32 * SUM (MAP CARD suspended)` by
    (drule ld_normal_data_geometry >> simp[]) >>
  `t.vs_alloca_next < 2 ** 254` by
    (drule_all lowerDloadTargetGeometryTheory.ld_charged_frontier_budget >>
     disch_then (assume_tac o CONJUNCT1) >>
     qpat_assum `dload_headroom_ok _ _ _ _`
       (mp_tac o CONJUNCT1 o REWRITE_RULE [dload_headroom_ok_def]) >>
     decide_tac) >>
  `dyn_floor CS s = dyn_floor CS vs0` by
    (drule decodeStopReachTheory.frame_reachable_while_unrestricted >> strip_tac >>
     drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >>
     simp[dyn_floor_def]) >>
  `FDOM AG SUBSET set (fn_ir_vars fn)` by
    (drule_all lowerDloadProvenanceSupportTheory.ld_annotated_prov_ir_vars >> simp[]) >>
  `!v. FLOOKUP (ld_erase AG) v = NONE ==>
    FLOOKUP G v = NONE \/ ?b z. FLOOKUP G v = SOME (b,z) /\
      dyn_floor CS s <= b /\ b + z < dimword (:256)` by asm_rewrite_tac[] >>
  drule_all ld_normal_decode_probe >>
  disch_then (qx_choose_then `probe` strip_assume_tac) >>
  `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
    (mp_tac (Q.INST [`G` |-> `G`, `tn` |-> `tn`, `inst` |-> `i`] decodeStopReachTheory.decode_frame_window) >>
     impl_tac >- simp[] >> disch_then (strip_assume_tac o CONJUNCT1) >>
     gvs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `code = [i]` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     simp[lower_dload_inst_supply_def]) >>
  `get_instruction gb t.vs_inst_idx = SOME i /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    s.vs_inst_idx < LENGTH bb.bb_instructions` by simp[get_instruction_def, EL_APPEND_EQN] >>
  `TAKE s.vs_inst_idx bb.bb_instructions = pre` by
    simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG] >>
  `lower_dload_insts_supply a0 bb.bb_instructions = (gb.bb_instructions,a3)` by
    (Cases_on `lower_dload_insts_supply a0 bb.bb_instructions` >>
     gvs[lower_dload_block_supply_def]) >>
  `ir_supply_covers_fn fa fn` by
    (drule lowerDloadPtrStaticTheory.fn_pass_step_input_covers_fn >> simp[]) >>
  `!h x. h < LENGTH bb.bb_instructions /\
    MEM (Var x) (EL h bb.bb_instructions).inst_operands ==>
    MEM x (fn_ir_vars fn) /\ MEM x a0.irs_used_vars` by
    (rpt gen_tac >> strip_tac >>
     `MEM (EL h bb.bb_instructions) (fn_insts fn)` by
       (simp[NoAsms, fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
        qexists_tac `bb` >> conj_tac
        >- (qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
              (ACCEPT_TAC o MATCH_MP venomExecProofsTheory.lookup_block_MEM)) >>
        irule EL_MEM >> first_assum ACCEPT_TAC) >>
     `MEM x (fn_ir_vars fn)` by
       (drule_all lowerDloadPtrStaticTheory.fn_ir_vars_operand >> simp[]) >>
     conj_tac >- first_assum ACCEPT_TAC >>
     `MEM x fa.irs_used_vars` by
       (qpat_assum `ir_supply_covers_fn fa fn` mp_tac >>
        simp[NoAsms, venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
             venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >>
        metis_tac[]) >>
     drule_all lowerDloadConfiguredOriginsTheory.lower_dload_blocks_supply_used_vars_mono >>
     simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule ld_decode_abort_prefix_supply >>
  goal_assum (drule_at (Pat `decode_abort_prefix_at _ _`)) >>
  goal_assum (drule_at (Pat `lower_dload_insts_supply _ _ = (_,a3)`)) >>
  asm_rewrite_tac[] >> metis_tac[]
QED

(* Diagnostic quotation only: not a definition, theorem, or closure claim.
   CS, lo, rpolicy and view are fixed environmental parameters. Context
   membership uses the actual per-function ctx_pass_stage certificates,
   NOT a hypothetical single supply fold across the context. Saved control
   certificates are indexed by the SAME index as saved data. *)
val ld_recursive_candidate =
  ``\vs0 CT projected_stk un gn j t.
    (?astk gstk k L AP AG tn fn i s ta ua V U E H BP BH live keys A
       suspended f fa fb bb gb a0 a1 a2 a3 pre post p code tail
       bpre bpost qpre qpost supports savedkeys s0 n.
      ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
      ld_stack_origin vs0 CS (MAP ld_erase_frame astk) fn s0 /\
      ld_normal_data CS fn V U lo E L H AP BP AG BH tn ua s ta
        astk live keys (32 * SUM (MAP CARD suspended)) A suspended gstk f /\
      V = set(fn_ir_vars fn) /\ U = {v | v IN V /\ ~retpc_var fn v} /\
      (?cpre cpost gpre gpost observed out.
        CS.ctx_functions = cpre ++ fn::cpost /\
        CT.ctx_functions = gpre ++ gn::gpost /\
        LENGTH cpre = LENGTH gpre /\
        fn_pass_step rpolicy (CFP_Simple VP_LowerDload) observed fa fn out /\
        out.fpo_function = gn /\
        observed.cu_context.ctx_entry = CS.ctx_entry /\
        observed.cu_context.ctx_global_reserved = CS.ctx_global_reserved /\
        ctx_fn_names observed.cu_context = ctx_fn_names CS /\
        view CT fn observed) /\
      lower_dload_function_supply fa fn = (gn,fb) /\
      fn.fn_blocks = bpre ++ bb::bpost /\
      lower_dload_blocks_supply fa bpre = (qpre,a0) /\
      lower_dload_block_supply a0 bb = (gb,a3) /\
      lower_dload_blocks_supply a3 bpost = (qpost,fb) /\
      gn.fn_blocks = qpre ++ gb::qpost /\
      bb.bb_instructions = pre ++ i::post /\
      lower_dload_insts_supply a0 pre = (p,a1) /\
      lower_dload_inst_supply a1 i = (code,a2) /\
      lower_dload_insts_supply a2 post = (tail,a3) /\
      gb.bb_instructions = p ++ code ++ tail /\ code <> [] /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block ta.vs_current_bb gn.fn_blocks = SOME gb /\
      s.vs_current_bb = ta.vs_current_bb /\ s.vs_prev_bb = ta.vs_prev_bb /\
      s.vs_inst_idx = LENGTH pre /\ ta.vs_inst_idx = LENGTH p /\
      active_inst fn i s /\ active_inst gn j t /\
      ~in_revert_forward fn s /\
      ((n = 0 /\ t = ta /\ un = ua /\ j = HD code) \/
       (0 < n /\ n < LENGTH code /\
        ld_target_prefix CT code ta ua n t un /\ j = EL n code)) /\
      projected_stk = MAP (\g.
        (g.lf_fn,g.lf_inst,g.lf_state,g.lf_tvar)) gstk /\
      keys = set(MAP (\a. a.inst_id)
        (FILTER (\a. a.inst_opcode = ALLOCA) (fn_insts gn))) DIFF
        set(MAP (\a. a.inst_id) (fn_insts fn)) /\
      LIST_REL (\a g. FINITE a /\ CARD a <= LENGTH
        (FILTER (\ii. ii.inst_opcode = DLOAD) (fn_insts g)))
        (A::suspended) (fn::MAP (\sf. sf.lf_fn) astk) /\
      LENGTH astk = LENGTH gstk /\ LENGTH supports = LENGTH astk /\
      LENGTH savedkeys = LENGTH astk /\ LENGTH suspended = LENGTH astk /\
      (!q. q < LENGTH astk ==>
        ld_saved_embedded
          {v | v IN EL q supports /\ ~retpc_var (EL q astk).lf_fn v}
          E (EL q savedkeys)
          (32 * SUM (MAP CARD (DROP (SUC q) suspended)))
          (EL q suspended) (EL q astk) (EL q gstk) /\
        (!v. v IN EL q supports ==>
          (lookup_var v (EL q astk).lf_state = NONE <=>
           lookup_var v (EL q gstk).lf_state = NONE)) /\
        (!v. (case FLOOKUP (EL q astk).lf_tvar v of NONE => {} | SOME m => m)
          SUBSET count 32) /\
        (!v. (case FLOOKUP (EL q gstk).lf_tvar v of NONE => {} | SOME m => m)
          SUBSET count 32) /\
        EL q supports = set(fn_ir_vars (EL q astk).lf_fn) /\
        (?sf tf sk stn origin sa sb cpre cpost gpre gpost observed out
            bs bt bpre bpost gp gt a b pre post p tail c d.
          sf = EL q astk /\ tf = EL q gstk /\
          ld_annotated_reachable vs0 CS (DROP (SUC q) astk) sk
            sf.lf_local sf.lf_params sf.lf_prov stn
            sf.lf_fn sf.lf_inst sf.lf_state /\ stn.t_var = sf.lf_tvar /\
          ld_stack_origin vs0 CS (MAP ld_erase_frame (DROP (SUC q) astk))
            sf.lf_fn origin /\
          sf.lf_inst.inst_opcode = INVOKE /\ tf.lf_inst = sf.lf_inst /\
          lower_dload_function_supply sa sf.lf_fn = (tf.lf_fn,sb) /\
          CS.ctx_functions = cpre ++ sf.lf_fn::cpost /\
          CT.ctx_functions = gpre ++ tf.lf_fn::gpost /\
          LENGTH cpre = LENGTH gpre /\
          fn_pass_step rpolicy (CFP_Simple VP_LowerDload)
            observed sa sf.lf_fn out /\
          out.fpo_function = tf.lf_fn /\ out.fpo_supply = sb /\
          observed.cu_context.ctx_entry = CS.ctx_entry /\
          observed.cu_context.ctx_global_reserved = CS.ctx_global_reserved /\
          ctx_fn_names observed.cu_context = ctx_fn_names CS /\
          view CT sf.lf_fn observed /\
          sf.lf_fn.fn_blocks = bpre ++ bs::bpost /\
          lower_dload_blocks_supply sa bpre = (gp,a) /\
          lower_dload_block_supply a bs = (bt,b) /\
          lower_dload_blocks_supply b bpost = (gt,sb) /\
          tf.lf_fn.fn_blocks = gp ++ bt::gt /\
          bs.bb_instructions = pre ++ sf.lf_inst::post /\
          lower_dload_insts_supply a pre = (p,c) /\
          lower_dload_inst_supply c sf.lf_inst = ([tf.lf_inst],d) /\
          lower_dload_insts_supply d post = (tail,b) /\
          bt.bb_instructions = p ++ tf.lf_inst::tail /\
          lookup_block sf.lf_state.vs_current_bb sf.lf_fn.fn_blocks = SOME bs /\
          lookup_block tf.lf_state.vs_current_bb tf.lf_fn.fn_blocks = SOME bt /\
          sf.lf_state.vs_inst_idx = LENGTH pre /\
          tf.lf_state.vs_inst_idx = LENGTH p /\
          sf.lf_state.vs_current_bb = tf.lf_state.vs_current_bb /\
          sf.lf_state.vs_prev_bb = tf.lf_state.vs_prev_bb /\
          sf.lf_state.vs_call_ctx = tf.lf_state.vs_call_ctx /\
          sf.lf_state.vs_tx_ctx = tf.lf_state.vs_tx_ctx /\
          sf.lf_state.vs_block_ctx = tf.lf_state.vs_block_ctx /\
          sf.lf_state.vs_prev_hashes = tf.lf_state.vs_prev_hashes /\
          sf.lf_state.vs_code = tf.lf_state.vs_code /\
          sf.lf_state.vs_data_section = tf.lf_state.vs_data_section /\
          sf.lf_state.vs_fmp = tf.lf_state.vs_fmp /\
          sf.lf_state.vs_call_entry_fmp = tf.lf_state.vs_call_entry_fmp /\
          sf.lf_state.vs_initial_fmp = tf.lf_state.vs_initial_fmp /\
          EL q savedkeys = set(MAP (\ii. ii.inst_id)
            (FILTER (\ii. ii.inst_opcode = ALLOCA) (fn_insts tf.lf_fn))) DIFF
            set(MAP (\ii. ii.inst_id) (fn_insts sf.lf_fn)) /\
          ((CS.ctx_entry = SOME sf.lf_fn.fn_name /\
            sf.lf_params = [] /\ tf.lf_params = [] /\
            entry_fn_no_params sf.lf_fn) \/
           (LENGTH sf.lf_params = LENGTH sf.lf_state.vs_params /\
            LENGTH tf.lf_params = LENGTH tf.lf_state.vs_params /\
            LENGTH sf.lf_state.vs_params = LENGTH tf.lf_state.vs_params /\
            (!z. z < LENGTH sf.lf_state.vs_params ==>
              ld_owned_value E (EL z sf.lf_params) (EL z tf.lf_params) {} {}
                (EL z sf.lf_state.vs_params) (EL z tf.lf_state.vs_params))))))) \/
    (?gb copypos endpos.
      lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
      revert_forward_pair gb copypos endpos /\
      copypos <= t.vs_inst_idx /\ t.vs_inst_idx <= endpos /\
      get_instruction gb t.vs_inst_idx = SOME j)``;

(* VALIDATION LEDGER -- PARTIAL, no constructor closure is asserted.

   Projection:
   ld_frame_reachable_projected_ind is checked. Its P ignores raw PG/G;
   synthetic gstk projection has exactly its operational tuple type. No
   scratch-inclusive target provenance equality is needed. This supersedes
   the purported raw-provenance bridge requirement in the older audit.

   Exceptional mode (proposed inclusive copy position):
   ld_revert_pair_suffix_step requires copypos < index <= endpos. It proves
   no Halt/IntRet, no request growth, stable block and next index in range.
   ld_revert_pair_suffix_enter handles copypos=index and successful OK,
   including no request growth and bounded next position. It does NOT itself
   state no Halt/IntRet at the copy. That dispatch fact must be verified.
   The transformed pair is obtained from ld_lower_revert_pair_suffix and
   revert_forward_pair_def, not assumed from arbitrary source indices.
   The quote currently uses the concrete target pair; configured membership
   may be redundant in this disjunct, since observations and preservation
   depend only on target syntax. This must be explicitly ruled in validation.

   Request consumer target (ptrDiscipline.taint_within_def):
   step_inst fuel CT j t = OK t' /\
   LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
     un.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
       (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
     un.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
       (t.vs_transient t.vs_call_ctx.cc_address).
   Exceptional mode should contradict strict growth, not transport memory.

   Halt consumer target (final_taint_def and taint_within_def):
   j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = Halt th ==>
     (step_taint j t th un).t_stor SUBSET
       D.d_stor th.vs_call_ctx.cc_address
         (th.vs_accounts th.vs_call_ctx.cc_address).storage /\
     (step_taint j t th un).t_trans SUBSET
       D.d_trans th.vs_call_ctx.cc_address
         (th.vs_transient th.vs_call_ctx.cc_address) /\
     (step_taint j t th un).t_imm SUBSET D.d_imm th.vs_immutables /\
     ret_taint un j t SUBSET D.d_ret th.vs_returndata.
   Exceptional mode should contradict Halt. Normal/strict phases require
   actual external/terminal producer facts; no statement here proves them.

   CONSTRUCTOR LEDGER (P means the single quotation above, N its first
   disjunct, R its second). The five exact substituted clause TERMS are
   ld_recursive_clause_goals below. None is asserted as a theorem.

   ENTRY -- C2.coverage / C2.control:
   Target clause: entry hypotheses ==> P vs0 CT [] entry_taint gn j t1.
   ld_frame_data_source_entry supplies annotated entry and reflexive data,
   but only for a SOURCE entered state s1. Needed residual:
     enters_block gn target0 t1 ==> ?fn s1 i fa fb.
       lower_dload_function_supply fa fn = (gn,fb) /\
       enters_block fn source0 s1 /\ active_inst fn i s1 /\
       [N with astk=gstk=[], k=0, L=H=AG=BH=FEMPTY,
        AP=BP=[], E=FEMPTY, A={}, suspended=[], n=0, ta=t1]
       OR R gn j t1.
   lower_dload_function_supply_enters_block is forward, not this backward
   residual. Actual ctx_pass_stage_def supplies indexed fn_pass_step
   certificates, NOT lower_dload_functions_supply over the whole context.
   The quote now retains that actual certificate with the chosen fa/fb.

   NEXT -- C2.control / C2.allocation.closure / C2.external.closure:
   Exact target successor is P vs0 CT stk (step_taint j t t' un) gn j'
     (t' with vs_inst_idx := SUC t.vs_inst_idx).
   For N, n+1<LENGTH code: ld_target_prefix_step_iff grows the same prefix;
   source annotation, saved witnesses and normal_data stay at the OLD anchor.
   For completion: ld_normal_ordinary_backward supplies source OK plus
   normal_data with ld_step_prov and step_taint for its enumerated opcodes.
   ld_annotated_reachable_next additionally needs ld_select_alloca and
   ld_erase L'=s'.vs_allocas. Configured successor supplies new pre/p split,
   not the data conjuncts. ALLOCA and macro boundaries own those data clauses.
   Exact saved-envelope residual when E becomes E': for each saved sf/tf
   and each z<LENGTH sf.lf_state.vs_params, preserve
     ld_owned_value E' (EL z sf.lf_params) (EL z tf.lf_params) {} {}
       (EL z sf.lf_state.vs_params) (EL z tf.lf_state.vs_params).
   E0345 updates saved DATA, not this extra indexed envelope. No new wrapper
   is inferred. R successor uses suffix_step or suffix_enter and the SAME
   target block/pair. Copy-to-R entry still needs the actual configured pair.

   BLOCK -- C2.control:
   Exact target is P vs0 CT stk (entry_taint_vars gn t' un) gn j' t1.
   ld_recursive_block_anchor proves that a successful target terminator
   retains the full normal certificate with n=0, code=[i], a2=a1, j=i,
   t=ta and un=ua. It excludes strict prefixes and the revert interval;
   it does NOT prove backward successful branch execution. The residual is
   source step_inst fuelS CS i s=OK s' /\ ~s'.vs_halted /\
     enters_block fn s' s1 /\ active_inst fn i' s1,
   together with N at s1/t1, AG'=ld_entry_prov fn s' AG and
   BH'=ld_entry_prov gn t' BH. This includes backward PHI data and configured
   positions, not just equal labels. R has opcode copy/ASSIGN/REVERT; only
   REVERT is a terminator, and it cannot produce OK. Hence no R block exit.

   CALL -- C2.calls:
   Supply makes INVOKE singleton and identical, so n=0, j=i and the new
   projected tuple is (gn,i,ta,ua.t_var). Choose synthetic saved tf from
   H/BP/BH and source saved sf from L/AP/AG, exactly ld_annotated_reachable_call.
   ld_call_entry_geometry_backward produces source args/setup/enters and
   child account at {} with charge A::suspended. ld_call_entry_memory covers
   memory only. Remaining formula is N at child entry with pushed witnesses,
   plus the new head's saved-envelope (ld_normal_data_envelope) and configured
   INVOKE certificate (the old current-position fields). Old q becomes SUC q;
   DROP(SUC(SUC q))(sf::astk)=DROP(SUC q)astk. No raw PG/G equation is needed.
   R cannot call: none of copy/ASSIGN/REVERT is INVOKE.

   RET -- C2.calls:
   The only IH is P with the saved tuple consed onto stk. Use projection to
   identify sf/tf and POP the indexed witnesses. Current source annotation
   plus ld_annotated_prefix_at_origin and ld_frame_return_complete can recover
   a completed source call; the IH itself is not a completed run.
   ld_nonopaque_ret_backward's precise result is source IntRet with the SAME
   rr record and unchanged source/target states. ld_annotated_call_pop then
   supplies the restored annotation, not an assumed completed-run premise.
   ld_return_pop_backward supplies account/frame/stack bounds but not all
   normal_data. The repair above now has direct producers for the missing
   retained caller slice: current ld_normal_data_frame, ld_frame_data_shared
   and ld_shared_state_def produce all nine equalities at push, including
   vs_call_entry_fmp. Old entries do not change. At pop, merge_callee_state
   retains call_ctx/tx_ctx/block_ctx/prev_hashes/code/data_section/fmp/
   call_entry_fmp/initial_fmp from the saved caller, and bind_outputs only
   updates variables, so precisely the saved slice supplies these fields.
   accounts/transient/immutables/outcomes/returndata instead come from CURRENT
   callee ld_shared_state. Current memory comes from ld_call_return_memory;
   old caller memory is never restored. Mask inclusions survive t_var reset.
   Saved parameter envelope supplies restored AP/BP and caller params. The
   caller's vs_labels are covered by saved ld_owned_vars, not the slice.

   Adoption audit (both constructors of the option): NONE leaves merge
   untouched. If source and target both have SOME p with the same p, fmp is
   overwritten equally; the other eight slice fields are untouched. Equal
   records with unequal adopted pointers are impossible; unequal return
   records would leave a genuine fmp residual and cannot be justified from
   the saved slice. For the frozen environment the actual return is RET:
   source fmp_free_ctx excludes RETFMP/DRET and lowering introduces neither;
   step_inst_intret_opcodes excludes every other non-INVOKE opcode. RET's
   result has iret_adopt_fmp=NONE by step_inst_base_def. This is a required
   dispatch proof in C2.calls, NOT an extra assumption on the return rule.
   The sibling o1LowerDloadRunnerExec[ret] contains this same opcode argument
   for its forward direction; it is not a backward reachability theorem.

   Reindexing audit for the repaired slice: ENTRY has no saved entries.
   NEXT/BLOCK leave saved states unchanged (even if E changes). CALL head
   is exactly current s/ta at phase zero; all nine equalities are current
   shared_state projections. Tail index SUC q uses old q. RET drops the head;
   new index q uses old SUC q; surviving saved states themselves are unchanged.
   No transport hypothesis on E or on mutable storage is required for this
   slice. R cannot return because copy/ASSIGN/REVERT cannot produce IntRet.
   Remaining C2.calls formula is the complete N at resumed caller with
     L=sf.lf_local, AP=sf.lf_params, H=tf.lf_local, BP=tf.lf_params,
     AG=DRESTRICT sf.lf_prov (COMPL(set sf.lf_inst.inst_outputs)),
     BH=DRESTRICT tf.lf_prov (COMPL(set tf.lf_inst.inst_outputs)),
   and tn/un t_var reset to the respective restricted saved tables, after
   binding the common rr.iret_values into the two merged states. Restrict
   owners only after restoring these surviving selections and envelopes.

   OBSERVATIONS -- C2.external.closure / C2.terminal:
   Exact targets are the two rows above. For N phase zero with unchanged
   instruction, source storage/transient masks come from taint_ok and target
   masks from ld_normal_data_masks; D transport still requires equality of
   the dead-set-observed state modulo source masks (dead_wf), not literal
   equality of relocated memory. For Halt also require the source Halt and
   return-byte correspondence; these are terminal residuals, not provided
   by ordinary OK backward execution. Strict phases use only the expansion
   opcodes ALLOCA/ADD/CODECOPY/MLOAD and cannot grow requests/Halt/IntRet.
   R uses suffix_step beyond copy. At copy, step_inst_base's RETURNDATACOPY
   branch has only operand-error, bounds-error, or OK write-memory results;
   it has no Halt/IntRet branch and suffix_enter proves request stability.
   These syntactic eliminations do not require a normal_data witness in R.

   Diagnostic status: the saved caller slice repairs E0348's specific missing
   producer and has push/preserve/pop producers at all five clauses. The
   remaining full-constructor and observation formulas above are residual
   PROOF obligations, not facts established by this diagnostic. Their owners
   are C2.coverage (entry/indexed witnesses), C2.control (configured/block/
   prefix/exceptional dispatch), C2.allocation.closure (ALLOCA and macro data),
   C2.calls (push/pop/envelope restoration/owner restriction/common return),
   C2.external.closure (request steps and dead-set transport) and C2.terminal
   (Halt/return-byte observations). No global invariant, closure lemma or
   observation theorem is asserted; global recursion needs those proofs.
*)

(* Term-only constructor substitution. These are obligations, NOT theorems.
   Keeping the actual five clause terms prevents a prose ledger from silently
   omitting a quantifier, a saved field, or the sole recursive premise of ret.
   In particular this creates no assumed-closure theorem. *)
val ld_recursive_clause_goals =
  let
    val (p, body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses, _) = dest_imp body
    val _ = if type_of p = type_of ld_recursive_candidate then ()
            else raise Fail "recursive candidate has wrong predicate type"
  in
    map (subst [p |-> ld_recursive_candidate]) (strip_conj clauses)
  end;
val _ = if length ld_recursive_clause_goals = 5 then ()
        else raise Fail "projected constructor inventory changed";

(* Geometry refinement is shared by historical entry and operational consumers. *)
fun ld_refine_geometry candidate =
  let
    val (args,body) = strip_abs candidate
    val (normal,exceptional) = dest_disj body
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val ta = named "ta"
    val stk = List.nth(args,2)
    val t = List.last args
    val refined = list_mk_exists(ws,mk_conj(b,``alloca_inv ^ta``))
  in list_mk_abs(args,
       list_mk_conj [``alloca_inv ^t``,
         ``!f i st tv. MEM (f,i,st,tv) ^stk ==> alloca_inv st``,
         mk_disj(refined,exceptional)]) end;
val ld_entry_geometry_history = ld_refine_geometry ld_recursive_candidate;
val ld_entry_geometry_history_goal =
  let
    val (p, body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses, _) = dest_imp body
    val clause = subst [p |-> ld_entry_geometry_history] (hd(strip_conj clauses))
    val (v0::ct::rest, b) = strip_forall clause
  in subst [v0 |-> mk_var("vs0", type_of v0),
            ct |-> mk_var("CT", type_of ct)] (list_mk_forall(rest,b)) end;

(* Specialize only the constructor's environment parameters. *)
val ld_recursive_entry_goal =
  let val (v0::ct::rest, body) = strip_forall (hd ld_recursive_clause_goals)
  in subst [v0 |-> mk_var("vs0", type_of v0),
            ct |-> mk_var("CT", type_of ct)]
       (list_mk_forall (rest, body))
  end;

(* Shared term builder, used on historical and operational bases separately. *)
val ld_indexed_saved_geometry = ``\lo E astk gstk savedkeys.
  !q. q < LENGTH astk ==>
    ?f. lo <= f /\ allocas_from f (EL q gstk).lf_state /\
      f <= (EL q gstk).lf_state.vs_alloca_next /\
      (!owner bs bt sz.
        ld_live (DROP (SUC q) astk) (EL q astk).lf_local
          (EL q astk).lf_params (EL q astk).lf_prov (owner,(bs,sz)) /\
        ld_site_entry E owner bs bt sz ==>
        bt+sz <= f \/ ?j. j NOTIN EL q savedkeys /\
          FLOOKUP (EL q gstk).lf_state.vs_allocas j = SOME(bt,sz))``;
fun ld_refine_saved candidate =
  let
    val (args,body) = strip_abs candidate
    val (normal,exceptional) = dest_disj body
    val (ws,b) = strip_exists normal
    fun named name =
      case List.filter (fn v => fst(dest_var v) = name) ws of
        [v] => v | _ => raise Fail ("missing unique normal witness: " ^ name)
    val astk = named "astk" and gstk = named "gstk"
    val E = named "E" and savedkeys = named "savedkeys"
    val _ = if length args = 7 andalso length ws > 0 andalso is_conj b
            then () else raise Fail "unexpected recursive candidate shape"
    val slice = rhs (concl (DEPTH_CONV BETA_CONV
      (list_mk_comb(ld_indexed_saved_geometry,
        [``lo:num``,E,astk,gstk,savedkeys]))))
    val refined = list_mk_abs(args,
      mk_disj(list_mk_exists(ws,mk_conj(b,slice)),exceptional))
    val (_,result) = strip_abs refined
    val _ = if aconv (snd(dest_disj result)) exceptional then ()
            else raise Fail "changed exceptional arm"
  in refined end;
val ld_source_guard =
  let val (_,body) = dest_forall (concl ld_normal_ordinary_next_backward)
  in List.nth (strip_conj (fst (dest_imp body)),1) end;

val ld_source_parameters = ``LIST_REL
  (\p q. (!x. p = SOME x ==> q = SOME x) /\
    (p = NONE ==> q = NONE \/ ?b z. q = SOME (b,z) /\
      dyn_floor CS vs0 <= b /\ b + z < dimword (:256)))
  (MAP (OPTION_MAP SND) (AP:((num # num) # num # num) option list)) PG``;

fun ld_source_history at_cut =
  let
    val (ws,b) = strip_exists ld_source_guard
    val [reach,off_cut,known,unknown] = strip_conj b
    val terms = if at_cut then [reach,off_cut,known,unknown]
                else [reach,known,unknown]
  in list_mk_exists(ws, list_mk_conj (terms @ [ld_source_parameters])) end;
val ld_stopped_source = ld_source_history false;
val ld_guarded_source = ld_source_history true;

fun ld_bind_source bindings tm =
  let fun bind v = case List.find (fn w => fst(dest_var v) = fst(dest_var w)) bindings of
        SOME w => v |-> w | NONE => v |-> v
  in subst (map bind (free_vars tm)) tm end;

Theorem ld_source_history_after_nonwindow[local]:
  ptr_discipline lo CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  (!n. s.vs_inst_idx = SUC n ==>
    ~(pure_decode_opcode (EL n bb.bb_instructions).inst_opcode \/
      MEM (EL n bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])) ==>
  ^ld_stopped_source
Proof
  strip_tac >>
  drule lowerDloadReachableDisciplineTheory.ld_annotated_ghosts >>
  disch_then drule >> strip_tac >>
  qexistsl_tac [`stk`, `PG`, `G`] >>
  asm_rewrite_tac[] >>
  drule_all decodeStopReachTheory.frame_reachable_after_nonwindow_while_not_decode_stop >>
  disch_then ACCEPT_TAC
QED

Triviality ld_source_history_after_next:
  ptr_discipline lo CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i
    (z with vs_inst_idx := SUC idx) /\
  lookup_block z.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = pre ++ prev::post /\ idx = LENGTH pre /\
  ~(pure_decode_opcode prev.inst_opcode \/
    MEM prev.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  ^(subst [``s:venom_state`` |-> ``(z:venom_state) with vs_inst_idx := SUC idx``]
    ld_stopped_source)
Proof
  strip_tac >>
  `lookup_block (z with vs_inst_idx := SUC idx).vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  `!n. (z with vs_inst_idx := SUC idx).vs_inst_idx = SUC n ==>
    ~(pure_decode_opcode (EL n bb.bb_instructions).inst_opcode \/
      MEM (EL n bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
    (qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `idx = LENGTH pre` SUBST1_TAC >>
     qpat_x_assum `~(pure_decode_opcode prev.inst_opcode \/ _)` mp_tac >>
     simp[NoAsms, EL_APPEND2]) >>
  drule_all ld_source_history_after_nonwindow >> disch_then ACCEPT_TAC
QED

Triviality ld_source_history_after_entry:
  ptr_discipline lo CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
  enters_block fn before s ==>
  ^ld_stopped_source
Proof
  strip_tac >>
  qpat_x_assum `enters_block fn before s` mp_tac >>
  simp[NoAsms, enters_block_def] >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by
    (drule eval_phis_preserves_current_bb >> simp[]) >>
  `!n. s.vs_inst_idx = SUC n ==>
    ~(pure_decode_opcode (EL n bb.bb_instructions).inst_opcode \/
      MEM (EL n bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
    (rpt strip_tac >>
     `n < phi_prefix_length bb.bb_instructions` by
       (qpat_x_assum `s.vs_inst_idx = SUC n` mp_tac >> simp[] >> decide_tac) >>
     drule phi_prefix_length_el_phi >>
     disch_then (fn th => fs[th, decodeAbortDefsTheory.pure_decode_opcode_def,
                              decodeAbortDefsTheory.operand_only_opcode_def])) >>
  drule_all ld_source_history_after_nonwindow >> simp[ld_erase_lookup]
QED

Theorem ld_source_guard_nonwindow[local]:
  ptr_discipline lo CS vs0 /\
  ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
  ~(pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP]) ==>
  ^ld_guarded_source
Proof
  strip_tac >>
  drule lowerDloadReachableDisciplineTheory.ld_annotated_ghosts >>
  disch_then drule >> strip_tac >>
  `~MEM i.inst_opcode [MLOAD; ILOAD; SHA3] /\
   ~pure_decode_opcode i.inst_opcode /\ i.inst_opcode <> ASSERT /\
   i.inst_opcode <> NOP` by fs[] >>
  drule_all decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  strip_tac >>
  qexistsl_tac [`stk`, `PG`, `G`] >> asm_rewrite_tac[]
QED

fun ld_map_combined_normal add candidate =
  let
    val (args,body) = strip_abs candidate
    val [current,saved,alternatives] = strip_conj body
    val (normal,exceptional) = dest_disj alternatives
    val (ws,b) = strip_exists normal
    val refined = list_mk_exists(ws, mk_conj(b, ld_bind_source (args @ ws) add))
  in list_mk_abs(args,list_mk_conj [current,saved,mk_disj(refined,exceptional)]) end;

val ld_historical_combined_base =
  ld_refine_geometry (ld_refine_saved ld_recursive_candidate);
val ld_historical_combined_candidate =
  ld_map_combined_normal ``(s:venom_state).vs_inst_idx = 0`` ld_historical_combined_base;
fun ld_historical_combined_entry_goal candidate =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
    val clause = subst [p |-> candidate] (hd(strip_conj clauses))
    val (v0::ct::rest,b) = strip_forall clause
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end;

fun ld_historical_entry_header candidate = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^(ld_historical_combined_entry_goal candidate)``;

val ld_static_run = ``\s. o1_initial_state_ok s /\
  s.vs_fmp = s.vs_initial_fmp /\ code_layout_valid s``;
fun ld_static_header tm = rhs (concl (DEPTH_CONV BETA_CONV
  (subst [``o1_run_state_ok`` |-> ld_static_run] tm)));

Theorem ld_historical_combined_entry_clause_static[local]:
  ^(ld_static_header (ld_historical_entry_header ld_historical_combined_candidate))
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all lower_dload_stage_lookup_indexed >> strip_tac >>
  `?raw. lower_dload_function_supply a f = (fn,raw)` by
    (qpat_x_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     simp[o1PassContractTheory.fn_pass_step_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `CS.ctx_entry = SOME name` by
    gvs[o1PassContractTheory.ctx_pass_stage_def] >>
  `fn_entry_label f = SOME lbl` by
    metis_tac[o1ContractLowerDloadTheory.lower_dload_function_supply_labels] >>
  `first_block_no_phi f` by
    (gvs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
         o1PassContractTheory.o1_fn_shape_def] >>
     metis_tac[lookup_function_MEM]) >>
  `wf_function f` by
    (gvs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
         o1PassContractTheory.o1_fn_shape_def] >>
     metis_tac[lookup_function_MEM]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     gvs[wf_function_def, fn_labels_def]) >>
  qpat_assum `active_inst fn inst s1`
    (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` by
    metis_tac[MEM_lookup_block] >>
  `s1.vs_current_bb = lbl` by
    (qpat_x_assum `enters_block fn _ s1` mp_tac >>
     simp[enters_block_def, NoAsms] >> strip_tac >> gvs[] >>
     drule eval_phis_only_updates_vs_vars >>
     disch_then (fn th => once_rewrite_tac[th]) >> simp[]) >>
  qmatch_asmsub_abbrev_tac `enters_block fn z s1` >>
  `z = vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
                  vs_inst_idx := 0|>` by simp[Abbr `z`] >>
  `lookup_block lbl fn.fn_blocks = SOME bb` by metis_tac[] >>
  drule_all lower_dload_top_entry_control >> strip_tac >>
  `alloca_inv s1` by
    (qpat_x_assum `s1 = z` SUBST_ALL_TAC >>
     qpat_x_assum `z = _` SUBST_ALL_TAC >>
     qpat_x_assum `o1_initial_state_ok vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_run_state_ok_def,
          unitTransformDefsTheory.o1_initial_state_ok_def,
          venomMemDefsTheory.alloca_inv_def,
          venomMemDefsTheory.allocas_non_overlapping_def,
          venomMemDefsTheory.alloca_next_valid_def]) >>
  BETA_TAC >> conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >> Cases_on `in_revert_forward f s1`
  >- suspend "revert"
  >> suspend "normal"
QED

Resume ld_historical_combined_entry_clause_static[normal]:
  disj1_tac >>
  qexistsl_tac [`[]`, `[]`, `0`, `FEMPTY`, `[]`, `FEMPTY`,
    `entry_taint`, `f`, `i`, `s1`, `s1`, `entry_taint`,
    `set(fn_ir_vars f)`, `{v | v IN set(fn_ir_vars f) /\ ~retpc_var f v}`,
    `FEMPTY`, `FEMPTY`, `[]`, `FEMPTY`, `{}`,
    `set(MAP (\a. a.inst_id) (FILTER (\a. a.inst_opcode = ALLOCA) (fn_insts fn)))
       DIFF set(MAP (\a. a.inst_id) (fn_insts f))`,
    `{}`, `[]`, `vs0.vs_alloca_next`, `a`, `raw`, `bb'`, `bb`,
    `a`, `a`, `amid`, `aend`, `[]`, `post'`, `[]`, `code`, `tail`,
    `[]`, `TL f.fn_blocks`, `[]`, `TL fn.fn_blocks`, `[]`, `[]`, `z`, `0`] >>
  simp[NoAsms, lower_dload_blocks_supply_def, lower_dload_insts_supply_def] >>
  reverse conj_tac
  >- (qpat_x_assum `s1 = z` SUBST_ALL_TAC >> simp[Abbr `z`]) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (irule ld_annotated_reachable_entry >>
      conj_tac
      >- (qpat_x_assum `s1 = z` SUBST_ALL_TAC >>
          qpat_x_assum `z = _` SUBST_ALL_TAC >>
          qpat_x_assum `o1_initial_state_ok vs0` mp_tac >>
          simp[NoAsms, o1PassContractTheory.o1_run_state_ok_def,
               unitTransformDefsTheory.o1_initial_state_ok_def]) >>
      conj_tac
      >- (qexists_tac `name` >> metis_tac[]) >>
      conj_tac >- (first_assum ACCEPT_TAC) >>
      qexists_tac `lbl` >> metis_tac[]) >>
  conj_tac
  >- (simp[NoAsms, Abbr `z`] >> irule ld_stack_origin_base >> metis_tac[]) >>
  conj_tac >- suspend "data" >>
  conj_tac
  >- (qexistsl_tac [`pre`, `post`, `before`, `after`, `observed`, `out`] >>
      simp[]) >>
  `f.fn_blocks = bb'::TL f.fn_blocks` by
    (qpat_x_assum `fn_entry_label f = _` mp_tac >>
     qpat_x_assum `lookup_block lbl f.fn_blocks = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `f.fn_blocks` >>
     simp[fn_entry_label_def, entry_block_def, lookup_block_def, FIND_thm] >>
     rpt strip_tac >> gvs[]) >>
  `fn.fn_blocks = bb::TL fn.fn_blocks /\
   lower_dload_blocks_supply aend (TL f.fn_blocks) = (TL fn.fn_blocks,raw)` by
    (qpat_x_assum `lower_dload_function_supply a f = _` mp_tac >>
     pure_rewrite_tac[lower_dload_function_supply_def] >>
     qpat_x_assum `f.fn_blocks = _` (fn th => once_rewrite_tac[th]) >>
     qpat_x_assum `lower_dload_block_supply a bb' = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> strip_tac >>
     Cases_on `lower_dload_blocks_supply aend (TL f.fn_blocks)` >>
     simp[lower_dload_function_supply_def, lower_dload_blocks_supply_def] >>
     strip_tac >> gvs[]) >>
  `s1.vs_inst_idx = 0` by
    (qpat_x_assum `s1 = z` SUBST_ALL_TAC >> simp[Abbr `z`]) >>
  metis_tac[]
QED

Resume ld_historical_combined_entry_clause_static[revert]:
  `s1.vs_inst_idx = 0` by
    (qpat_x_assum `s1 = z` SUBST_ALL_TAC >> simp[Abbr `z`]) >>
  `?endpos. revert_forward_pair bb' 0 endpos` by
    (qpat_x_assum `in_revert_forward f s1` mp_tac >>
     qpat_x_assum `lookup_block lbl f.fn_blocks = _` mp_tac >>
     qpat_x_assum `s1.vs_current_bb = lbl` mp_tac >>
     qpat_x_assum `s1.vs_inst_idx = 0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[in_revert_forward_def, revert_forward_at_def] >>
     rpt strip_tac >> gvs[] >>
     metis_tac[revert_forward_pair_def, prim_recTheory.NOT_LESS_0]) >>
  disj2_tac >> qexistsl_tac [`bb`, `0`, `endpos`] >>
  `revert_forward_pair bb 0 endpos` by
    (drule_all ld_lower_revert_pair_zero >> simp[]) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  conj_tac >- (first_assum ACCEPT_TAC) >>
  simp[NoAsms] >> conj_tac >- decide_tac >>
  simp[get_instruction_def, NoAsms] >> metis_tac[]
QED

Resume ld_historical_combined_entry_clause_static[data]:
  `CS.ctx_entry = SOME f.fn_name /\ entry_fn_no_params f` by
    (qpat_x_assum `o1_ctx_shape CS` mp_tac >>
     qpat_x_assum `lookup_function name CS.ctx_functions = SOME f` mp_tac >>
     qpat_x_assum `CS.ctx_entry = SOME name` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `MEM f CS.ctx_functions /\ f.fn_name = name` by
       metis_tac[lookup_function_MEM, lookup_function_selected_name] >>
     gvs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
         o1PassContractTheory.o1_fn_shape_def]) >>
  qpat_x_assum `s1 = z` SUBST_ALL_TAC >>
  qpat_x_assum `z = _` SUBST_ALL_TAC >>
  qpat_x_assum `o1_initial_state_ok vs0` mp_tac >>
  simp[NoAsms, o1PassContractTheory.o1_run_state_ok_def,
       unitTransformDefsTheory.o1_initial_state_ok_def] >> strip_tac >>
  qpat_x_assum `CS.ctx_entry = SOME f.fn_name` mp_tac >>
  qpat_x_assum `entry_fn_no_params f` mp_tac >>
  qpat_x_assum `lo = vs0.vs_alloca_next` mp_tac >>
  qpat_x_assum `vs0.vs_allocas = FEMPTY` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
  simp[ld_normal_data_def, lowerDloadCoverageInvariantTheory.ld_frame_data_initial,
       lowerDloadAllocationTheory.ld_alloc_account_init,
       ld_frame_bound_def, ld_stack_bound_def, ld_live_def, ld_selected_def,
       lowerDloadRelocationTheory.ld_byte_rel_def, allocas_from_def] >>
  simp[lowerDloadLifetimeTheory.ld_site_bytes_def, entry_taint_def, op_taint_def] >>
  rpt strip_tac >> BasicProvers.VAR_EQ_TAC >> rewrite_tac[]
QED

Finalise ld_historical_combined_entry_clause_static[local]

Theorem ld_historical_combined_entry_clause[local]:
  ^(ld_historical_entry_header ld_historical_combined_base)
Proof
  disch_tac >> mp_tac ld_historical_combined_entry_clause_static >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  BETA_TAC >> rpt (ho_match_mp_tac MONO_ALL >> gen_tac) >>
  ho_match_mp_tac MONO_IMP >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED
val _ = save_thm ("ld_historical_combined_entry_clause",
                  ld_historical_combined_entry_clause);
val ld_entry_geometry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_entry_geometry_history_goal``;

Theorem ld_entry_geometry_history_clause_static[local]:
  ^(ld_static_header ld_entry_geometry_header)
Proof
  strip_tac >> mp_tac ld_historical_combined_entry_clause_static >>
  (impl_tac >- asm_rewrite_tac []) >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspecl_then [`name`,`fn`,`lbl`,`inst`,`s1`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac []) >> BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> conj_tac
  >- (rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (fn th =>
        let val old = CONJUNCT1 th in
          assume_tac (CONJUNCT1 (CONJUNCT1 old)) >> assume_tac (CONJUNCT2 old)
        end) >>
      conj_tac >> first_assum ACCEPT_TAC) >>
  simp[]
QED


val ld_recursive_entry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_entry_goal``;

Theorem ld_recursive_entry_clause_static:
  ^(ld_static_header ld_recursive_entry_header)
Proof
  strip_tac >>
  mp_tac ld_entry_geometry_history_clause_static >>
  (impl_tac >- simp[]) >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!name fn lbl inst s1. _`
    (qspecl_then [`name`, `fn`, `lbl`, `inst`, `s1`] mp_tac) >>
  (impl_tac >- simp[]) >> BETA_TAC >>
  disch_then (mp_tac o CONJUNCT2 o CONJUNCT2) >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem ld_recursive_entry_clause:
  ^ld_recursive_entry_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac ld_recursive_entry_clause_static >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

(* Entry history only: the checked theorem above keeps its expanded statement.
   All subsequent operational clauses use the corrected single binding below.
   The saved raw endpoint is independent of dispatcher postprocessing. *)
val ld_entry_history_candidate = ld_recursive_candidate;
val ld_entry_history_conclusion = concl ld_recursive_entry_clause;
val ld_recursive_candidate =
  let
    val count = ref 0
    fun saved_supply_eq tm =
      is_eq tm andalso
      (let val (l,r) = dest_eq tm in
         is_var r andalso fst(dest_var r) = "sb" andalso
         is_comb l andalso is_const (rator l) andalso
         same_const (rator l) (rator ``out.fpo_supply``)
       end handle HOL_ERR _ => false)
    fun repair tm =
      if is_conj tm andalso saved_supply_eq (rand(rator tm)) then
        (count := !count + 1; repair (rand tm))
      else if is_abs tm then
        let val (v,b) = dest_abs tm in mk_abs(v,repair b) end
      else if is_comb tm then mk_comb(repair(rator tm),repair(rand tm))
      else tm
    val corrected = repair ld_entry_history_candidate
  in if !count = 1 then corrected
     else raise Fail "expected exactly one saved raw/configured equality"
  end;
val _ = if aconv ld_entry_history_conclusion (concl ld_recursive_entry_clause)
        then () else raise Fail "historical entry statement changed";
val ld_recursive_clause_goals =
  let
    val (p, body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses, _) = dest_imp body
  in map (subst [p |-> ld_recursive_candidate]) (strip_conj clauses) end;

(* Literal saved-clause interface, extracted only from the operational quote. *)
val ld_recursive_saved =
  let
    val (_,body) = strip_abs ld_recursive_candidate
    val (_,normal) = strip_exists (fst (dest_disj body))
    val indexed = List.filter
      (fn tm => is_forall tm andalso
        fst(dest_var(fst(dest_forall tm))) = "q") (strip_conj normal)
    val (q,guarded) = dest_forall (hd indexed)
    val (_,saved) = dest_imp guarded
    val e = hd (List.filter (fn v => fst(dest_var v) = "E") (free_vars saved))
    val result = list_mk_abs([e,q],saved)
  in
    if length indexed = 1 andalso aconv (rhs(concl((DEPTH_CONV BETA_CONV)(mk_comb(mk_comb(result,e),q))))) saved
    then result else raise Fail "saved clause extraction mismatch"
  end;

(* Synchronized saved-stack extension; the inventory remains the quote above. *)
val ld_recursive_saved_push =
  let
    fun extend (name,head) =
      let val v = hd (filter (fn v => fst(dest_var v) = name)
                            (free_vars ld_recursive_saved))
          val ty = listSyntax.dest_list_type (type_of v)
      in v |-> listSyntax.mk_cons(mk_var(head,ty),v) end
  in subst (map extend [("astk","sf"),("gstk","tf"),
        ("supports","V"),("savedkeys","keys"),("suspended","A")])
       ld_recursive_saved end;

Theorem ld_recursive_saved_cons[local]:
  (!q. q < LENGTH gstk ==> (^ld_recursive_saved) E q) /\
  (^ld_recursive_saved_push) E 0 ==>
  !q. q < LENGTH (tf::gstk) ==> (^ld_recursive_saved_push) E q
Proof
  BETA_TAC >>
  pure_rewrite_tac [EL, HD, TL, DROP_def, LENGTH, numTheory.NOT_SUC, prim_recTheory.PRE, COND_CLAUSES] >>
  disch_tac >> Cases
  >- (pure_rewrite_tac [EL, HD, TL, DROP_def, LENGTH, numTheory.NOT_SUC, prim_recTheory.PRE, COND_CLAUSES] >>
      disch_tac >> qpat_x_assum `_ /\ _` (ACCEPT_TAC o CONJUNCT2)) >>
  pure_rewrite_tac [EL, HD, TL, DROP_def, LENGTH, numTheory.NOT_SUC, prim_recTheory.PRE, COND_CLAUSES] >>
  strip_tac >>
  qpat_x_assum `_ /\ _` (mp_tac o CONJUNCT1) >>
  disch_then (qspec_then `n` mp_tac) >>
  (impl_tac >- fs[]) >>
  pure_rewrite_tac [arithmeticTheory.ADD1, arithmeticTheory.ADD_SUB] >>
  disch_then ACCEPT_TAC
QED

Theorem ld_recursive_saved_support[local]:
  q < LENGTH astk /\
  (!owner bs sz. ld_selected (EL q astk).lf_local (EL q astk).lf_params
    (EL q astk).lf_prov (owner,(bs,sz)) ==>
    FLOOKUP E' owner = FLOOKUP E owner) ==>
  ((^ld_recursive_saved) E q ==> (^ld_recursive_saved) E' q)
Proof
  BETA_TAC >> strip_tac >>
  ho_match_mp_tac MONO_AND >> conj_tac
  >- (strip_tac >> irule lowerDloadOwnerTransportTheory.ld_saved_embedded_support >>
      qexists_tac `E` >> asm_rewrite_tac []) >>
  rpt (FIRST [disch_then ACCEPT_TAC, ho_match_mp_tac MONO_AND, conj_tac]) >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  strip_tac >> asm_rewrite_tac [] >>
  disj2_tac >> gen_tac >> strip_tac >>
  irule lowerDloadOwnerTransportTheory.ld_owned_value_support >>
  qexists_tac `E` >> conj_tac
  >- (gvs[] >> rpt gen_tac >> strip_tac >>
      first_x_assum irule >>
      simp[ld_selected_def] >> qexistsl_tac [`bs'`, `sz`] >>
      disj2_tac >> disj1_tac >>
      rewrite_tac [MEM_EL] >> qexists_tac `z` >> gvs[]) >>
  gvs[]
QED

val ld_recursive_inside =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (normal,_) = dest_disj body
    val (ws,b) = strip_exists normal
    val n = List.last ws
    val code = hd (filter (fn v => fst(dest_var v) = "code") ws)
    val bounded = list_mk_exists(ws,mk_conj(b,``SUC ^n < LENGTH ^code``))
  in list_mk_abs(args,bounded) end;

Theorem ld_active_lookup_el[local]:
  ALL_DISTINCT (MAP (\bb. bb.bb_label) gn.fn_blocks) /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  active_inst gn j t ==>
  j = EL t.vs_inst_idx gb.bb_instructions
Proof
  rw[active_inst_def] >>
  `lookup_block t.vs_current_bb gn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> simp[]) >> gvs[]
QED

(* One fixed-anchor intermediate transition, generalized over its invariant. *)
val ld_recursive_anchor_normal =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (ws,b) = strip_exists (fst(dest_disj body))
    val ta = hd (filter (fn v => fst(dest_var v) = "ta") ws)
    val p = ``P:venom_state->bool``
  in list_mk_abs(p::args,list_mk_exists(ws,mk_conj(b,mk_comb(p,ta)))) end;
val ld_recursive_anchor_inside =
  let
    val (args,body) = strip_abs ld_recursive_anchor_normal
    val (ws,b) = strip_exists body
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n"
    val code = named "code"
  in list_mk_abs(args,list_mk_exists(ws,mk_conj(b,``SUC ^n < LENGTH ^code``))) end;

(* The packaging parameter sees the witnesses that remain fixed across a
   strict prefix. This is not a predicate on the anchor alone: saved geometry
   must refer to the very same environment and stack witnesses. *)
val ld_recursive_witness_normal =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (ws,b) = strip_exists (fst(dest_disj body))
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val fixed = map named ["E","astk","gstk","savedkeys","ta","AP","AG","tn","fn","i","s"]
    val q = mk_var("Q",type_of (list_mk_abs(fixed,``T``)))
  in list_mk_abs(q::args,
       list_mk_exists(ws,mk_conj(b,list_mk_comb(q,fixed)))) end;
val ld_recursive_witness_inside =
  let
    val (args,body) = strip_abs ld_recursive_witness_normal
    val (ws,b) = strip_exists body
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n" and code = named "code"
  in list_mk_abs(args,list_mk_exists(ws,
       mk_conj(b,``SUC ^n < LENGTH ^code``))) end;

Theorem ld_recursive_witness_prefix_next[local]:
  !Q.
  o1_ctx_shape CS /\
  (^ld_recursive_witness_inside) Q vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_witness_normal) Q vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >> BETA_TAC >> strip_tac >>
  `ld_target_prefix CT code ta ua n t un` by
    asm_simp_tac (srw_ss()) [ld_target_prefix_empty] >>
  `j = EL n code` by (asm_simp_tac (srw_ss()) [EL]) >>
  `ld_target_prefix CT code ta ua (SUC n)
     (z with vs_inst_idx := SUC t.vs_inst_idx)
     (step_taint j t z un)` by
    (rewrite_tac [ld_target_prefix_step_iff] >>
     qexistsl_tac [`t`,`un`,`z`,`fuel`] >>
     qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     qpat_x_assum `ld_target_prefix _ _ _ _ n _ _` mp_tac >>
     simp[EL,ld_target_prefix_empty]) >>
  `i.inst_opcode IN {DLOAD;DLOADBYTES}` by
    (spose_not_then assume_tac >>
     `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
       fs[IN_INSERT,IN_SING] >>
     qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     qpat_x_assum `SUC n < LENGTH code` mp_tac >>
     simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gvs[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) gn.fn_blocks)` by
    (drule o1_ctx_shape_distinct_block_labels >>
     disch_then (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     impl_tac >- simp[] >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (mp_tac o CONJUNCT1) >>
     pure_rewrite_tac [fn_labels_def] >>
     disch_then SUBST1_TAC >> simp[]) >>
  drule_all lower_dload_configured_prefix_labels >> strip_tac >>
  qpat_x_assum `(z with vs_inst_idx := _).vs_current_bb = _` (assume_tac o SRULE []) >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by
    (qpat_x_assum `lookup_block ta.vs_current_bb _ = SOME gb` mp_tac >> simp[]) >>
  drule_all ld_active_lookup_el >> strip_tac >>
  drule_all lowerDloadPositionBoundaryTheory.ld_target_prefix_position >>
  strip_tac >>
  `j' = EL (SUC n) code` by
    (qpat_x_assum `j' = EL _ _` mp_tac >> asm_rewrite_tac []) >>
  qexistsl_tac [`astk`,`gstk`,`k`,`L`,`AP`,`AG`,`tn`,`fn`,`i`,`s`,
    `ta`,`ua`,`V`,`U`,`E`,`H`,`BP`,`BH`,`live`,`keys`,`A`,`suspended`,
    `f`,`fa`,`fb`,`bb`,`gb`,`a0`,`a1`,`a2`,`a3`,`pre`,`post`,`p`,
    `code`,`tail`,`bpre`,`bpost`,`qpre`,`qpost`,`supports`,`savedkeys`,
    `s0`,`SUC n`] >>
  asm_rewrite_tac [] >> simp[] >>
  qexistsl_tac [`cpre`,`cpost`,`gpre`,`gpost`,`observed`,`out`] >>
  asm_rewrite_tac []
QED

Theorem ld_recursive_anchor_prefix_next[local]:
  !P.
  o1_ctx_shape CS /\
  (^ld_recursive_anchor_inside) P vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_anchor_normal) P vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >>
  qspec_then `\E astk gstk savedkeys ta AP AG tn fn i s. P ta` mp_tac
    ld_recursive_witness_prefix_next >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> disch_then ACCEPT_TAC
QED

Theorem ld_recursive_prefix_next:
  o1_ctx_shape CS /\
  (^ld_recursive_inside) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  qspec_then `\_. T` mp_tac ld_recursive_anchor_prefix_next >>
  BETA_TAC >>
  RULE_ASSUM_TAC BETA_RULE >>
  (impl_tac >- (pure_rewrite_tac [AND_CLAUSES] >> asm_rewrite_tac [])) >>
  disch_tac >> BETA_TAC >> disj1_tac >>
  pop_assum (mp_tac o BETA_RULE) >>
  pure_rewrite_tac [AND_CLAUSES] >> disch_then ACCEPT_TAC
QED

(* A post-anchor predicate is retained only by the normal alternative. *)
fun ld_retain_anchor candidate q =
  let
    val (args,body) = strip_abs candidate
    val (normal,exceptional) = dest_disj body
    val (ws,b) = strip_exists normal
    val ta = hd (filter (fn v => fst(dest_var v) = "ta") ws)
  in list_mk_abs(args,mk_disj(list_mk_exists(ws,mk_conj(b,mk_comb(q,ta))),
                            exceptional)) end;
val ld_recursive_post_anchor =
  ld_retain_anchor ld_recursive_candidate ``Q:venom_state -> bool``;

Theorem ld_recursive_exceptional_next_anchor[local]:
  !Q.
  revert_forward_pair bb copypos endpos /\
  copypos <= t.vs_inst_idx /\ t.vs_inst_idx <= endpos /\
  get_instruction bb t.vs_inst_idx = SOME j /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME bb /\
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_post_anchor) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >> strip_tac >>
  drule_all ld_revert_pair_interval_step >> strip_tac >>
  `~is_terminator j.inst_opcode /\ z.vs_requests = t.vs_requests /\
   (next_inst z).vs_current_bb = t.vs_current_bb /\
   copypos < (next_inst z).vs_inst_idx /\
   (next_inst z).vs_inst_idx <= endpos` by metis_tac[] >>
  `z.vs_inst_idx = t.vs_inst_idx` by
    (irule step_inst_preserves_inst_idx >> metis_tac[]) >>
  `next_inst z = (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    simp[venomStateTheory.next_inst_def, arithmeticTheory.ADD1] >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
      gn.fn_blocks = SOME bb` by
    (qpat_x_assum `(next_inst z).vs_current_bb = _` mp_tac >>
     qpat_x_assum `lookup_block t.vs_current_bb _ = _` mp_tac >> simp[]) >>
  drule_all ld_active_lookup_el >> strip_tac >>
  BETA_TAC >> disj2_tac >> qexistsl_tac [`bb`,`copypos`,`endpos`] >>
  asm_rewrite_tac [] >>
  `endpos < LENGTH bb.bb_instructions` by
    gvs[contextCodegenRelTheory.revert_forward_pair_def,
        venomInstTheory.get_instruction_def] >>
  qpat_x_assum `copypos < (next_inst z).vs_inst_idx` mp_tac >>
  qpat_x_assum `(next_inst z).vs_inst_idx <= endpos` mp_tac >>
  simp[venomStateTheory.next_inst_def, venomInstTheory.get_instruction_def] >>
  rpt strip_tac >> simp[]
QED

Theorem ld_recursive_exceptional_next:
  revert_forward_pair bb copypos endpos /\
  copypos <= t.vs_inst_idx /\ t.vs_inst_idx <= endpos /\
  get_instruction bb t.vs_inst_idx = SOME j /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME bb /\
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `\s. T` mp_tac ld_recursive_exceptional_next_anchor >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

(* EXCEPTIONAL ENTRY AUDIT (not a theorem or an assumed closure).

   Arbitrary raw supplies permit this transport-breaking collision:
   ASSIGN formal_var_0 = 0; DLOAD 0 -> loaded; DLOADBYTES 0 0 0;
   RETURNDATACOPY 0 formal_var_0 0; REVERT 0 0.
   Empty used-vars lets the inserted ALLOCA overwrite formal_var_0. Source
   (3,4) is a pair; target (7,8) is not. Reserving the two source variables
   restores the pair. This is NOT a counterexample to the configured pass.

   Required semantic interface for a general proof:
   For source operands x,y whose variables belong to block_ir_vars bb,
     same_after_assigns (REVERSE (TAKE c bb.bb_instructions)) x y
       ==> same_after_assigns (REVERSE before) x y.
   Generated ALLOCA/ADD outputs must be separated from these variables.
   Non-ASSIGN writes are NOT ignored: step_back_assign returns NONE on a
   matching output. DLOAD's final MLOAD has exactly its original outputs;
   generated writes can be skipped only with freshness. DLOADBYTES removes
   any malformed original outputs, so a universal resolution EQUALITY is
   not justified without shape; forward same_after_assigns transport is the
   appropriate prospective interface. Malformed lowering branches are kept.

   Literal suffix from ld_lower_revert_pair_suffix:
     before ++ copy :: (mid ++ rev :: after), EVERY ASSIGN mid.
   The three pair clauses reduce separately to:
     same_after_assigns (REVERSE before) src (Lit 0w);
     same_after_assigns (REVERSE before) p
       (resolve_block_assigns (REVERSE mid) p');
     same_after_assigns (REVERSE before) rds
       (resolve_block_assigns (REVERSE mid) rds').
   The middle resolution is literally unchanged. Its resulting operands
   are either original operands or ASSIGN sources in mid, hence supported
   by block_ir_vars bb. Each clause needs the forward prefix interface;
   none follows just from interval opcode preservation.

   CFGNorm supply_*_cong lemmas require equal-length LIST_REL with equal
   opcodes/outputs and identical ASSIGNs. They do not apply to a 1:N DLOAD
   expansion. supply_block_image_revert_forward_pair is CFGNorm-specific.

   Premise producers for the quotation below:
   - fn_pass_step: lookup_unique_function in observed, and covers_unit fa
     observed. Together these supply coverage of fn_ir_vars fn.
   - fn.fn_blocks=bpre++bb::bpost: block variables are function variables.
   - lower_dload_blocks_supply fa bpre=(qpre,a0): used-vars monotonicity
     (lower_dload_blocks_supply_vars) transports coverage to block supply.
   - segment decomposition: existing candidate and supply append lemmas
     provide the block and TAKE-prefix equations; fresh_ir_var_contract
     separates each generated name from initial used-vars, monotonically.
   No new source shape assumption is needed merely for the intended forward
   same_after_assigns transport. It remains UNPROVED, not a premise available
   to later proofs. Configuration must produce the coverage premise.

   Consumer cases still distinct:
   - ordinary completion arriving at copy: this boundary gives pair syntax
     only; source/target successor positions and lookup still need producers.
   - block entry at copy index zero: ld_lower_revert_pair_zero already gives
     pair syntax. Actual PHI execution and entry positions remain separate.
   - entry at REVERT endpoint: in_revert_forward includes this endpoint too.
     Same pair transport would locate the shifted endpoint, not copypos.
     A prefix lowering length equation and actual endpoint position are
     still needed. A copy-only entry argument cannot cover this branch.
   Thus neither full NEXT/BLOCK closure nor normal-to-exceptional execution
   is asserted by this ledger or its typechecked prospective quotation.
*)
val ld_revert_entry_prospective = ``
  EVERY (\v. MEM v a.irs_used_vars) (block_ir_vars bb) /\
  revert_forward_pair bb c e /\
  lower_dload_block_supply a bb = (gb,b) /\
  lower_dload_insts_supply a (TAKE c bb.bb_instructions) = (before,q) ==>
  revert_forward_pair gb (LENGTH before) (LENGTH before + (e-c))``;

val ld_recursive_exceptional =
  let val (args,b) = strip_abs ld_recursive_candidate
  in list_mk_abs(args,snd(dest_disj b)) end;

Theorem ld_recursive_configured_revert_exceptional[local]:
  fn_pass_step rpolicy (CFP_Simple VP_LowerDload) observed fa fn out /\
  fn.fn_blocks = bpre ++ bb::bpost /\
  lower_dload_blocks_supply fa bpre = (qpre,a0) /\
  lower_dload_block_supply a0 bb = (gb,a3) /\
  in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lower_dload_insts_supply a0 (TAKE s.vs_inst_idx bb.bb_instructions) = (p,a1) /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  t.vs_inst_idx = LENGTH p /\
  get_instruction gb t.vs_inst_idx = SOME j ==>
  (^ld_recursive_exceptional) vs0 CT stk un gn j t
Proof
  strip_tac >>
  `MEM fn observed.cu_context.ctx_functions /\ ir_supply_covers_unit fa observed` by
    (fs[o1PassContractTheory.fn_pass_step_def,
        venomFnScheduleRunnerTheory.lookup_unique_function_def, AllCaseEqs()] >>
     `MEM fn (FILTER (\f. f.fn_name = fn.fn_name)
        observed.cu_context.ctx_functions)` by simp[] >> gvs[MEM_FILTER]) >>
  `EVERY (\v. MEM v fa.irs_used_vars) (FLAT (MAP inst_ir_vars bb.bb_instructions))` by
    (fs[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
        venomFnScheduleRunnerTheory.list_subset_def, irSupplyTheory.unit_ir_vars_def,
        irSupplyTheory.fn_ir_vars_def, irSupplyTheory.block_ir_vars_def,
        EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     fs[lambdify irSupplyTheory.block_ir_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[MEM_APPEND, MEM]) >>
  `EVERY (\v. MEM v a0.irs_used_vars) (FLAT (MAP inst_ir_vars bb.bb_instructions))` by
    (drule ld_blocks_supply_used_vars_mono >> fs[EVERY_MEM] >> metis_tac[]) >>
  drule_all ld_configured_revert_interval_entry >> strip_tac >>
  BETA_TAC >>
  qexistsl_tac [`gb`, `copypos`, `endpos`] >> gvs[]
QED

Theorem ld_recursive_configured_revert_anchor[local]:
  !Q.
  fn_pass_step rpolicy (CFP_Simple VP_LowerDload) observed fa fn out /\
  fn.fn_blocks = bpre ++ bb::bpost /\
  lower_dload_blocks_supply fa bpre = (qpre,a0) /\
  lower_dload_block_supply a0 bb = (gb,a3) /\
  in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lower_dload_insts_supply a0 (TAKE s.vs_inst_idx bb.bb_instructions) = (p,a1) /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  t.vs_inst_idx = LENGTH p /\
  get_instruction gb t.vs_inst_idx = SOME j ==>
  (^ld_recursive_post_anchor) vs0 CT stk un gn j t
Proof
  gen_tac >> strip_tac >> BETA_TAC >> disj2_tac >>
  irule (BETA_RULE ld_recursive_configured_revert_exceptional) >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at (Pat `lower_dload_insts_supply _ (TAKE _ _) = _`)) >>
  goal_assum (drule_at (Pat `fn_pass_step _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `lower_dload_blocks_supply _ _ = _`)) >>
  goal_assum (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Theorem ld_recursive_configured_revert_entry:
  fn_pass_step rpolicy (CFP_Simple VP_LowerDload) observed fa fn out /\
  fn.fn_blocks = bpre ++ bb::bpost /\
  lower_dload_blocks_supply fa bpre = (qpre,a0) /\
  lower_dload_block_supply a0 bb = (gb,a3) /\
  in_revert_forward fn s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  lower_dload_insts_supply a0 (TAKE s.vs_inst_idx bb.bb_instructions) = (p,a1) /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  t.vs_inst_idx = LENGTH p /\
  get_instruction gb t.vs_inst_idx = SOME j ==>
  (^ld_recursive_candidate) vs0 CT stk un gn j t
Proof
  qspec_then `\s. T` mp_tac ld_recursive_configured_revert_anchor >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

(* A successful singleton NEXT cannot leave the configured block. *)
Theorem ld_singleton_next_post_nonempty[local]:
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
  gb.bb_instructions = p ++ i::tail /\
  t.vs_inst_idx = LENGTH p /\
  lower_dload_insts_supply a post = (tail,b) /\
  ~is_terminator i.inst_opcode /\ step_inst fuel CT i t = OK z /\
  active_inst gn j (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  post <> []
Proof
  strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by simp[] >>
  qpat_x_assum `active_inst _ _ _` mp_tac >>
  simp[active_inst_def] >> rpt strip_tac >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME bb` by (irule MEM_lookup_block >> simp[]) >>
  gvs[lower_dload_insts_supply_def]
QED

Theorem ld_source_singleton_next_active[local]:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = pre ++ i::i'::rest /\
  s.vs_inst_idx = LENGTH pre /\ ~is_terminator i.inst_opcode ==>
  !s'. step_inst fuel CS i s = OK s' ==>
    active_inst fn i' (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  strip_tac >> gen_tac >> strip_tac >>
  drule_all step_preserves_control_flow >> strip_tac >>
  simp[active_inst_def] >> qexists_tac `bb` >>
  simp[EL_APPEND2] >> metis_tac[lookup_block_MEM,lookup_block_label]
QED

val ld_external_opcodes = ``[CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]``;

fun ld_restrict_opcode_zero allowed guard =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (normal,_) = dest_disj body
    val (ws,b) = strip_exists normal
    fun named s = case filter (fn v => fst(dest_var v) = s) ws of
      v::_ => v | [] => raise Fail ("missing witness " ^ s)
    val n = named "n"
    val i = named "i"
    val fnv = named "fn"
    val read_guard = ld_bind_source (args @ ws) guard
    val restriction = [``^n = 0``, ``MEM ^i.inst_opcode ^allowed``, ``opaque_use_ok ^fnv``]
    val restricted = list_mk_exists(ws, list_mk_conj
      (b :: restriction @ (if aconv read_guard boolSyntax.T then [] else [read_guard])))
  in list_mk_abs(args,restricted) end;

fun ld_recursive_opcode_zero allowed = ld_restrict_opcode_zero allowed ld_guarded_source;
val ld_ordinary_opcodes =
  let val (_,b) = dest_forall (concl ld_normal_ordinary_next_backward)
      val (pre,_) = dest_imp b
      val member = hd (filter
        (can (match_term ``MEM (ii:instruction).inst_opcode ops``))
        (strip_conj pre))
  in find_term listSyntax.is_list member end;
val ld_recursive_ordinary_zero = ld_recursive_opcode_zero ld_ordinary_opcodes;
val ld_recursive_external_zero = ld_restrict_opcode_zero ld_external_opcodes ``T``;
val ld_recursive_singleton_zero = ld_recursive_opcode_zero ``ops:opcode list``;

(* The callback is universally closed independently of the configured witnesses. *)
val ld_singleton_next_callback =
  let val tm = ``!nt.
    ld_annotated_reachable vs0 CS astk k L AP AG tn fn i s /\
    ^ld_source_guard /\
    ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
    mem_inv dload_headroom_ok CS vs0 /\
    callee_first names CS.ctx_functions /\ ld_stack_origin vs0 CS stk fn s0 /\
    LIST_REL (\A g. FINITE A /\
      CARD A <= LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)))
      (A::suspended) (fn::MAP (\f. f.cf_fn) stk) /\
    (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\ opaque_use_ok fn /\
    U = {v | v IN V /\ ~retpc_var fn v} /\
    (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
    ~in_revert_forward fn s /\ MEM i.inst_opcode ops /\
    ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
      astk live keys d A suspended gstk f /\
    step_inst fuel CT i t = OK t' /\ ~is_terminator i.inst_opcode /\
    (!s'. step_inst fuel CS i s = OK s' ==>
      active_inst fn j (s' with vs_inst_idx := SUC s.vs_inst_idx)) ==>
    ?s'. step_inst fuel CS i s = OK s' /\
      ld_annotated_reachable vs0 CS astk k L AP (ld_step_prov AP AG L i)
        (step_taint i s s' tn) fn j (s' with vs_inst_idx := SUC s.vs_inst_idx) /\
      ld_normal_data CS fn V U lo E L H AP BP
        (ld_step_prov AP AG L i) (ld_step_prov BP BH H i)
        (step_taint i s s' tn) (step_taint i t t' un)
        (s' with vs_inst_idx := SUC s.vs_inst_idx) (t' with vs_inst_idx := nt)
        astk live keys d A suspended gstk f``
  in list_mk_forall(filter (fn v => fst(dest_var v) <> "ops") (free_vars tm),tm) end;

Triviality ld_external_next_callback:
  ^(subst [``ops:opcode list`` |-> ld_external_opcodes] ld_singleton_next_callback)
Proof
  rpt gen_tac >> strip_tac >>
  drule_all ld_normal_external_next_backward >> disch_then irule
QED

Triviality ld_external_opcode_nonwindow:
  MEM i.inst_opcode ^ld_external_opcodes ==>
  ~(pure_decode_opcode i.inst_opcode \/ MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])
Proof
  simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def] >>
  rpt strip_tac >> gvs[]
QED

(* R observes only the unchanged saved indices; Q observes the new anchor. *)
fun ld_retain_saved_normal normal =
  let
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val fixed = map named ["E","astk","gstk","savedkeys"]
    val r = mk_var("R",type_of (list_mk_abs(fixed,``T``)))
  in list_mk_exists(ws,mk_conj(b,list_mk_comb(r,fixed))) end;
val ld_recursive_ordinary_witness_zero =
  let val (args,b) = strip_abs ld_recursive_ordinary_zero
  in list_mk_abs(args,ld_retain_saved_normal b) end;
val ld_recursive_ordinary_witness_post =
  let val (args,b) = strip_abs ld_recursive_candidate
      val (normal,exceptional) = dest_disj b
  in ld_retain_anchor
       (list_mk_abs(args,mk_disj(ld_retain_saved_normal normal,exceptional)))
       ``Q:venom_state -> bool`` end;

fun ld_retain_stopped_normal args normal =
  let val (ws,b) = strip_exists normal
  in list_mk_exists(ws,mk_conj(b,ld_bind_source (args @ ws) ld_stopped_source)) end;
val ld_recursive_singleton_witness_post =
  let val (args,b) = strip_abs ld_recursive_ordinary_witness_post
      val (normal,exceptional) = dest_disj b
  in list_mk_abs(args,mk_disj(ld_retain_stopped_normal args normal,exceptional)) end;

Theorem ld_singleton_witness_forget[local]:
  (^ld_recursive_singleton_witness_post) vs0 CT stk un gn j t ==>
  (^ld_recursive_ordinary_witness_post) vs0 CT stk un gn j t
Proof
  BETA_TAC >> ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val ld_recursive_singleton_witness_zero =
  let val (args,b) = strip_abs ld_recursive_singleton_zero
  in list_mk_abs(args,ld_retain_saved_normal b) end;
val ld_recursive_external_witness_zero =
  let val (args,b) = strip_abs ld_recursive_external_zero
  in list_mk_abs(args,ld_retain_saved_normal b) end;

Theorem ld_recursive_singleton_next_witness[local]:
  !ops. (^ld_singleton_next_callback) /\
  (!op. MEM op ops ==> op <> DLOAD /\ op <> DLOADBYTES /\ op <> INVOKE) ==>
  !R Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_singleton_witness_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_singleton_witness_post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >> disch_then (CONJUNCTS_THEN2 (mk_asm "next") assume_tac) >>
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n = 0` SUBST1_TAC >> simp[] >> NO_TAC) >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved") >>
  `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES /\
    i.inst_opcode <> INVOKE` by
    (first_x_assum irule >> first_assum ACCEPT_TAC) >>
  `code = [i] /\ a2 = a1` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     simp[lower_dload_inst_supply_def] >> metis_tac[]) >>
  `j = i` by (qpat_x_assum `j = HD code` mp_tac >> simp[]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  qpat_x_assum `i = HD code` kall_tac >>
  qpat_x_assum `t = ta` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `un = ua` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `a2 = a1` SUBST_ALL_TAC >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks)` by
    (drule o1_ctx_shape_distinct_block_labels >>
     disch_then (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     impl_tac >- simp[] >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (mp_tac o CONJUNCT1) >>
     pure_rewrite_tac [fn_labels_def] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `gb.bb_instructions = p ++ i::tail` by
    (asm_rewrite_tac [] >> pure_rewrite_tac [GSYM APPEND_ASSOC,APPEND] >> REFL_TAC) >>
  `lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
   t.vs_inst_idx = LENGTH p /\
   lower_dload_insts_supply a1 post = (tail,a3) /\
   ~is_terminator i.inst_opcode /\ step_inst fuel CT i t = OK z` by
    asm_rewrite_tac [] >>
  drule_at (Pat `lookup_block _ _ = _`) ld_singleton_next_post_nonempty >>
  disch_then drule_all >> strip_tac >>
  Cases_on `post` >- gvs[] >>
  rename1 `bb.bb_instructions = pre ++ i::i'::rest` >>
  `!s'. step_inst fuel CS i s = OK s' ==>
     active_inst fn i' (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (mp_then Any mp_tac ld_source_singleton_next_active) >>
     disch_then (fn th => rpt strip_tac >> drule_all th >> simp[])) >>
  `MEM i (fn_insts fn)` by
    (qpat_x_assum `active_inst fn i s` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `!v. MEM (Var v) i.inst_operands ==> v IN V` by
    (rpt strip_tac >> asm_rewrite_tac [] >>
     irule ld_original_operand_support >> goal_assum (drule_at Any) >>
     first_assum ACCEPT_TAC) >>
  `LIST_REL (\A g. FINITE A /\ CARD A <= LENGTH
      (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts g)))
    (A::suspended) (fn::MAP (\f. f.cf_fn) (MAP ld_erase_frame astk))` by
    (qpat_assum `LIST_REL _ (A::suspended) _`
       (strip_assume_tac o SRULE []) >>
     simp[MAP_MAP_o,ld_erase_frame_def,combinTheory.o_DEF]) >>
  Q.SUBGOAL_THEN `^ld_source_guard` ASSUME_TAC
  >- (qexistsl_tac [`stk'`, `PG`, `G`] >> asm_rewrite_tac []) >>
  asm_x "next" drule_all >>
  disch_then (qspec_then `SUC t.vs_inst_idx` mp_tac) >> strip_tac >>
  `ld_erase L = s'.vs_allocas` by
    (qpat_assum `ld_annotated_reachable _ _ _ _ L AP _ _ _ i' _`
       (mp_tac o MATCH_MP lowerDloadOwnershipTheory.ld_annotated_local_maps) >>
     simp[]) >>
  `active_inst fn i' (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
    (qpat_assum `!s'. step_inst fuel CS i s = OK s' ==> _` drule >> simp[]) >>
  Q.SUBGOAL_THEN
    `^(subst [hd (List.filter (fn v => fst(dest_var v) = "AG") (free_vars ld_stopped_source)) |-> ``ld_step_prov AP AG L i``,
        ``tn:taint`` |-> ``step_taint i s s' tn``,
        ``i:instruction`` |-> ``i':instruction``,
        ``s:venom_state`` |-> ``s' with vs_inst_idx := SUC s.vs_inst_idx``]
      ld_stopped_source)` ASSUME_TAC
  >- (drule_all lowerDloadReachableDisciplineTheory.ld_annotated_while_next >>
      disch_then ACCEPT_TAC) >>
  `s'.vs_current_bb = s.vs_current_bb /\
   s'.vs_prev_bb = s.vs_prev_bb /\
   z.vs_current_bb = t.vs_current_bb /\
   z.vs_prev_bb = t.vs_prev_bb` by
    (qpat_assum `step_inst fuel CT i t = OK z` mp_tac >>
     qpat_assum `step_inst fuel CS i s = OK s'` mp_tac >>
     qpat_assum `~is_terminator i.inst_opcode` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule_all step_preserves_control_flow >> strip_tac >>
     qpat_x_assum `step_inst fuel CT i t = OK z` kall_tac >>
     drule_all step_preserves_control_flow >> simp[]) >>
  Cases_on `lower_dload_inst_supply a1 i'` >>
  rename1 `lower_dload_inst_supply a1 i' = (nextcode,nexta)` >>
  Cases_on `lower_dload_insts_supply nexta rest` >>
  rename1 `lower_dload_insts_supply nexta rest = (nexttail,enda)` >>
  `tail = nextcode ++ nexttail /\ enda = a3` by
    (qpat_assum `lower_dload_insts_supply a1 (i'::rest) = _`
       (mp_tac o PURE_REWRITE_RULE [Once lower_dload_insts_supply_def]) >>
     simp[] >> strip_tac >> simp[]) >>
  `nextcode <> []` by
    metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty] >>
  `lower_dload_insts_supply a0 (pre ++ [i]) = (p ++ [i],a1)` by
    (irule lowerDloadSupplySegmentTheory.lower_dload_insts_supply_append_forward >>
     goal_assum (drule_at Any) >>
     simp[lower_dload_insts_supply_def]) >>
  `j' = HD nextcode` by
    (`lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
        gn.fn_blocks = SOME gb` by
       (simp_tac (srw_ss()) [] >> metis_tac[]) >>
     qpat_assum `active_inst gn j' _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- asm_rewrite_tac []) >>
     simp[EL_APPEND2] >> Cases_on `nextcode`
     >- metis_tac[] >> simp[]) >>
  Cases_on `in_revert_forward fn (s' with vs_inst_idx := SUC s.vs_inst_idx)`
  >- suspend "revert_successor" >>
  disj1_tac >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `ld_step_prov AP AG L i`,
    `step_taint i s s' tn`, `fn`, `i'`,
    `s' with vs_inst_idx := SUC s.vs_inst_idx`,
    `z with vs_inst_idx := SUC t.vs_inst_idx`, `step_taint i t z un`,
    `V`, `U`, `E`, `H`, `BP`, `ld_step_prov BP BH H i`, `live`, `keys`,
    `A`, `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`,
    `nexta`, `a3`, `pre ++ [i]`, `rest`, `p ++ [i]`, `nextcode`,
    `nexttail`, `bpre`, `bpost`, `qpre`, `qpost`, `supports`, `savedkeys`,
    `s0`, `0`] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  asm "saved" (fn th => asm_rewrite_tac [th]) >>
  conj_tac
  >- (qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
      asm_rewrite_tac []) >>
  simp[GSYM APPEND_ASSOC] >>
  conj_tac
  >- (qpat_x_assum `lookup_block s.vs_current_bb _ = SOME bb` mp_tac >>
      asm_rewrite_tac []) >>
  qpat_x_assum `lookup_block t.vs_current_bb _ = SOME gb` mp_tac >>
  asm_rewrite_tac []
QED

Resume ld_recursive_singleton_next_witness[revert_successor]:
  `lookup_block (s' with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb
     fn.fn_blocks = SOME bb /\
   lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by
    (simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `lower_dload_insts_supply a0
     (TAKE (s' with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx
        bb.bb_instructions) = (p ++ [i],a1)` by
    (simp_tac (srw_ss()) [] >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `(z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = LENGTH (p ++ [i])` by
    simp[] >>
  `get_instruction gb (z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = SOME j'` by
    (simp[get_instruction_def, EL_APPEND2] >>
     Cases_on `nextcode` >- fs[] >> simp[]) >>
  disj2_tac >>
  irule (BETA_RULE ld_recursive_configured_revert_exceptional) >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at (Pat `lower_dload_insts_supply _ (TAKE _ _) = _`)) >>
  goal_assum (drule_at (Pat `fn_pass_step _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `lower_dload_blocks_supply _ _ = _`)) >>
  goal_assum (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Finalise ld_recursive_singleton_next_witness[local]

Theorem ld_recursive_ordinary_next_witness[local]:
  !R Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_ordinary_witness_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_ordinary_witness_post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `^ld_ordinary_opcodes` mp_tac ld_recursive_singleton_next_witness >>
  (impl_tac >-
    (conj_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC ld_normal_ordinary_next_backward) >>
     simp[MEM] >> rpt strip_tac >> gvs[])) >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  irule ld_singleton_witness_forget >>
  first_x_assum irule >> asm_rewrite_tac[]
QED

Theorem ld_recursive_external_next_witness[local]:
  !R Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_external_witness_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_ordinary_witness_post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `^ld_external_opcodes` mp_tac ld_recursive_singleton_next_witness >>
  (impl_tac >-
    (conj_tac >- ACCEPT_TAC ld_external_next_callback >>
     simp[MEM] >> rpt strip_tac >> gvs[])) >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  irule ld_singleton_witness_forget >>
  first_x_assum irule >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `(^ld_recursive_external_witness_zero) _ _ _ _ _ _ _` mp_tac >>
  BETA_TAC >> rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  asm_rewrite_tac [] >>
  drule ld_external_opcode_nonwindow >> strip_tac >>
  drule_all ld_source_guard_nonwindow >>
  disch_then ACCEPT_TAC
QED

Theorem ld_recursive_ordinary_next_anchor[local]:
  !Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_ordinary_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_post_anchor) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >>
  qspecl_then [`\E astk gstk savedkeys. T`,`Q`] mp_tac
    ld_recursive_ordinary_next_witness >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

Theorem ld_recursive_ordinary_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_ordinary_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `\s. T` mp_tac ld_recursive_ordinary_next_anchor >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

val ld_recursive_alloca_zero =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (normal,_) = dest_disj body
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n"
    val i = named "i"
  in list_mk_abs(args,list_mk_exists(ws,
       list_mk_conj [b, ``^n = 0``, ``^i.inst_opcode = ALLOCA``])) end;

val ld_recursive_alloca_witness_zero =
  let
    val (args,b) = strip_abs ld_recursive_alloca_zero
    val (ws,nb) = strip_exists (ld_retain_saved_normal b)
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val E = named "E" and astk = named "astk" and L = named "L"
    val AP = named "AP" and AG = named "AG"
    val gstk = named "gstk" and savedkeys = named "savedkeys"
    val EN = mk_var("EN",type_of E)
    val R = mk_var("R",type_of (list_mk_abs([E,astk,gstk,savedkeys],``T``)))
    val transfer = ``!^EN.
      (!owner bs sz. ld_live ^astk ^L ^AP ^AG (owner,(bs,sz)) ==>
        FLOOKUP ^EN owner = FLOOKUP ^E owner) ==>
      ^R ^EN ^astk ^gstk ^savedkeys``
  in list_mk_abs(args,list_mk_exists(ws,mk_conj(nb,transfer))) end;

Theorem ld_recursive_alloca_next_witness[local]:
  !R Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (^ld_recursive_alloca_witness_zero) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_singleton_witness_post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n = 0` SUBST1_TAC >> simp[] >> NO_TAC) >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved") >>
  `code = [i] /\ a2 = a1` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     simp[lower_dload_inst_supply_def] >> metis_tac[]) >>
  `j = i` by (qpat_x_assum `j = HD code` mp_tac >> simp[]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  qpat_x_assum `i = HD code` kall_tac >>
  qpat_x_assum `t = ta` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `un = ua` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `a2 = a1` SUBST_ALL_TAC >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks)` by
    (drule o1_ctx_shape_distinct_block_labels >>
     disch_then (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     impl_tac >- simp[] >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (mp_tac o CONJUNCT1) >>
     pure_rewrite_tac [fn_labels_def] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
  `gb.bb_instructions = p ++ i::tail` by
    (asm_rewrite_tac [] >> pure_rewrite_tac [GSYM APPEND_ASSOC,APPEND] >> REFL_TAC) >>
  `lookup_block t.vs_current_bb gn.fn_blocks = SOME gb /\
   t.vs_inst_idx = LENGTH p /\
   lower_dload_insts_supply a1 post = (tail,a3) /\
   ~is_terminator i.inst_opcode /\ step_inst fuel CT i t = OK z` by
    asm_rewrite_tac [] >>
  drule_at (Pat `lookup_block _ _ = _`) ld_singleton_next_post_nonempty >>
  disch_then drule_all >> strip_tac >>
  Cases_on `post` >- gvs[] >>
  rename1 `bb.bb_instructions = pre ++ i::i'::rest` >>
  `lo <= s.vs_alloca_next` by
    (irule ld_ptr_reachable_frontier_floor >>
     drule ld_annotated_erasure >> metis_tac[]) >>
  `?sz. i.inst_operands = [Lit sz]` by
    (qpat_x_assum `step_inst fuel CT i t = OK z` mp_tac >>
     qpat_x_assum `i.inst_opcode = ALLOCA` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     Cases_on `?sz. i.inst_operands = [Lit sz]` >- simp[] >>
     drule_all lowerDloadAllocaHeadroomTheory.ld_alloca_malformed_failure >>
     disch_then (qspecl_then [`t`,`fuel`,`CT`] mp_tac) >> simp[]) >>
  `?outvar. i.inst_outputs = [outvar]` by
    (qpat_x_assum `step_inst fuel CT i t = OK z` mp_tac >>
     simp[step_inst_non_invoke,step_inst_base_opcode_eqs,exec_alloca_def,
          AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  `MEM i (fn_insts fn)` by
    (qpat_x_assum `active_inst fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `i.inst_id NOTIN keys` by (asm_rewrite_tac [] >> simp[MEM_MAP] >> metis_tac[]) >>
  `wf_function fn` by
    (qpat_x_assum `o1_ctx_shape CS` mp_tac >>
     simp[o1PassContractTheory.o1_ctx_shape_def,EVERY_MEM,
          o1PassContractTheory.o1_fn_shape_def] >>
     disch_then (qspec_then `fn` mp_tac) >> simp[]) >>
  `raw_reachable vs0 CS fn i s` by
    (irule ld_frame_reachable_raw >> drule ld_annotated_erasure >> metis_tac[]) >>
  `ld_alloc_account keys (32 * SUM (MAP CARD suspended)) A s t` by
    (drule ld_normal_data_geometry >> simp[]) >>
  `CARD A <= LENGTH (FILTER (\i. i.inst_opcode = DLOAD) (fn_insts fn)) /\
   LIST_REL (\a g. CARD a <= LENGTH (FILTER (\i. i.inst_opcode = DLOAD)
     (fn_insts g.cf_fn))) suspended (MAP ld_erase_frame astk)` by
    (qpat_assum `LIST_REL _ (A::suspended) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[LIST_REL_EL_EQN,ld_erase_frame_def] >>
     rpt strip_tac >> fs[EL_MAP,ld_erase_frame_def] >>
     first_x_assum (qspec_then `n` mp_tac) >> simp[EL_MAP]) >>
  Cases_on `lower_dload_inst_supply a1 i'` >>
  rename1 `lower_dload_inst_supply a1 i' = (nextcode,nexta)` >>
  Cases_on `lower_dload_insts_supply nexta rest` >>
  rename1 `lower_dload_insts_supply nexta rest = (nexttail,enda)` >>
  `tail = nextcode ++ nexttail /\ enda = a3` by
    (qpat_assum `lower_dload_insts_supply a1 (i'::rest) = _`
       (mp_tac o PURE_REWRITE_RULE [Once lower_dload_insts_supply_def]) >>
     simp[] >> strip_tac >> simp[]) >>
  `ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
     astk (live DELETE (0,k)) keys (32 * SUM (MAP CARD suspended))
     A suspended gstk f` by (irule ld_normal_data_serial_delete >> metis_tac[]) >>
  qpat_x_assum `ld_normal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ live _ _ _ _ _ _`
    kall_tac >>
  `FLOOKUP L i.inst_id = NONE ==> (0,k) NOTIN live DELETE (0,k)` by simp[] >>
  `lower_dload_insts_supply nexta rest = (nexttail,a3)` by metis_tac[] >>
  drule_all ld_configured_alloca_next_backward >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  `s'.vs_current_bb = s.vs_current_bb /\
   s'.vs_prev_bb = s.vs_prev_bb /\
   z.vs_current_bb = t.vs_current_bb /\
   z.vs_prev_bb = t.vs_prev_bb` by
    (qpat_assum `step_inst fuel CT i t = OK z` mp_tac >>
     qpat_assum `step_inst fuel CS i s = OK s'` mp_tac >>
     qpat_assum `i.inst_opcode = ALLOCA` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `~is_terminator i.inst_opcode` by simp[is_terminator_def] >>
     drule_all step_preserves_control_flow >> strip_tac >>
     qpat_x_assum `step_inst fuel CT i t = OK z` kall_tac >>
     drule_all step_preserves_control_flow >> simp[]) >>
  `nextcode <> []` by
    metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty] >>
  `j' = HD nextcode` by
    (`lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
        gn.fn_blocks = SOME gb` by
       (simp_tac (srw_ss()) [] >> metis_tac[]) >>
     qpat_assum `active_inst gn j' _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- asm_rewrite_tac []) >>
     simp[EL_APPEND2] >> Cases_on `nextcode`
     >- metis_tac[] >> simp[]) >>
  `!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
      FLOOKUP E' owner = FLOOKUP E owner` by
    (rpt strip_tac >>
     `SND owner < k` by
       (qpat_assum `ld_annotated_reachable _ _ _ k _ _ _ _ _ _ _`
          (mp_then Any mp_tac ld_annotated_serial) >>
        disch_then drule >> simp[]) >>
     `owner <> (0,k)` by (strip_tac >> gvs[]) >>
     Cases_on `FLOOKUP L i.inst_id = NONE` >>
     simp[FLOOKUP_UPDATE]) >>
  `R E' astk gstk savedkeys` by
    (qpat_x_assum `!EN. _ ==> R EN astk gstk savedkeys` irule >>
     first_assum ACCEPT_TAC) >>
  Cases_on `in_revert_forward fn (s' with vs_inst_idx := SUC s.vs_inst_idx)`
  >- suspend "revert_successor" >>
  disj1_tac >>
  qexistsl_tac [`astk`, `gstk`, `k'`, `L'`, `AP`, `ld_step_prov AP AG L' i`,
    `step_taint i s s' tn`, `fn`, `i'`,
    `s' with vs_inst_idx := SUC s.vs_inst_idx`,
    `z with vs_inst_idx := SUC t.vs_inst_idx`, `step_taint i t z un`,
    `V`, `U`, `E'`, `H'`, `BP`, `ld_step_prov BP BH H' i`,
    `if FLOOKUP L i.inst_id = NONE then (0,k) INSERT (live DELETE (0,k))
     else live DELETE (0,k)`, `keys`,
    `A`, `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`,
    `nexta`, `a3`, `pre ++ [i]`, `rest`, `p ++ [i]`, `nextcode`,
    `nexttail`, `bpre`, `bpost`, `qpre`, `qpost`, `supports`, `savedkeys`,
    `s0`, `0`] >>
  reverse conj_tac
  >- (`lookup_block s'.vs_current_bb fn.fn_blocks = SOME bb` by
        (qpat_assum `s'.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
         first_assum ACCEPT_TAC) >>
      `~(pure_decode_opcode i.inst_opcode \/
         MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def] >>
      drule_all ld_source_history_after_next >> disch_then ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  asm_rewrite_tac [] >>
  conj_tac
  >- (qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
      asm_rewrite_tac []) >>
  pure_rewrite_tac [GSYM APPEND_ASSOC] >>
  suspend "saved_successor"
QED

Resume ld_recursive_alloca_next_witness[revert_successor]:
  `lookup_block (s' with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb
     fn.fn_blocks = SOME bb /\
   lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by
    (simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `lower_dload_insts_supply a0
     (TAKE (s' with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx
        bb.bb_instructions) = (p ++ [i],a1)` by
    (simp_tac (srw_ss()) [] >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `(z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = LENGTH (p ++ [i])` by
    simp[] >>
  `get_instruction gb (z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = SOME j'` by
    (simp[get_instruction_def, EL_APPEND2] >>
     Cases_on `nextcode` >- metis_tac[] >> simp[]) >>
  BETA_TAC >> disj2_tac >>
  irule (BETA_RULE ld_recursive_configured_revert_exceptional) >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at (Pat `lower_dload_insts_supply _ (TAKE _ _) = _`)) >>
  goal_assum (drule_at (Pat `fn_pass_step _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `lower_dload_blocks_supply _ _ = _`)) >>
  goal_assum (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Resume ld_recursive_alloca_next_witness[saved_successor]:
  all_tac >>
  drule lowerDloadProvenanceSupportTheory.ld_annotated_active_inst >> strip_tac >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- (qpat_x_assum `lookup_block s.vs_current_bb _ = SOME bb` mp_tac >> simp[]) >>
  conj_tac >- (qpat_x_assum `lookup_block t.vs_current_bb _ = SOME gb` mp_tac >> simp[]) >>
  conj_tac >- simp[] >>
  conj_tac >- simp[] >>
  conj_tac >- (qpat_x_assum `active_inst fn i' _` mp_tac >> simp[]) >>
  qmatch_goalsub_abbrev_tac `ld_saved_embedded _ EN _ _ _ _ _` >>
  `!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
      FLOOKUP EN owner = FLOOKUP E owner` by
    (qpat_x_assum `!owner bs sz. ld_live astk L AP AG (owner,(bs,sz)) ==>
       FLOOKUP E' owner = FLOOKUP E owner` mp_tac >>
     simp[Abbr `EN`]) >>
  qx_gen_tac `q` >> strip_tac >>
  `(^ld_recursive_saved) EN q` by
    (irule ld_recursive_saved_support >>
     conj_tac >- metis_tac[] >>
     qexists_tac `E` >> conj_tac
     >- (rpt strip_tac >> first_assum irule >>
         simp[ld_live_def] >> metis_tac[MEM_EL]) >>
     BETA_TAC >> asm "saved" (qspec_then `q` mp_tac) >> simp[]) >>
  pop_assum mp_tac >> BETA_TAC >> asm_rewrite_tac []
QED

Finalise ld_recursive_alloca_next_witness[local]

Theorem ld_recursive_alloca_next_anchor[local]:
  !Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (^ld_recursive_alloca_zero) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_post_anchor) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >>
  qspecl_then [`\E astk gstk savedkeys. T`, `Q`] mp_tac ld_recursive_alloca_next_witness >>
  BETA_TAC >> simp_tac pure_ss [AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP] >>
  disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem ld_recursive_alloca_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (^ld_recursive_alloca_zero) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `\s. T` mp_tac ld_recursive_alloca_next_anchor >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

val ld_recursive_block_zero =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (ws,b) = strip_exists (fst (dest_disj body))
    fun named s = hd (filter (fn v => fst(dest_var v) = s) (ws @ args))
    val n = named "n" and code = named "code" and i = named "i"
    val a2 = named "a2" and a1 = named "a1"
    val j = named "j" and t = named "t" and ta = named "ta"
    val un = named "un" and ua = named "ua"
  in list_mk_abs(args,list_mk_exists(ws,
       list_mk_conj [b, ``^n = 0``, ``^code = [^i]``, ``^a2 = ^a1``,
         ``^j = ^i``, ``^t = ^ta``, ``^un = ^ua``])) end;

val ld_recursive_block_witness_candidate =
  let val (args,b) = strip_abs ld_recursive_candidate
      val (normal,exceptional) = dest_disj b
  in list_mk_abs(args,mk_disj(ld_retain_saved_normal normal,exceptional)) end;
val ld_recursive_block_witness_zero =
  let val (args,b) = strip_abs ld_recursive_block_zero
  in list_mk_abs(args,ld_retain_saved_normal b) end;

Theorem ld_recursive_block_anchor_witness[local]:
  !R. (^ld_recursive_block_witness_candidate) vs0 CT stk un gn j t /\
  is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z ==>
  (^ld_recursive_block_witness_zero) vs0 CT stk un gn j t
Proof
  gen_tac >> reverse (BETA_TAC >> strip_tac)
  >- (drule_all ld_revert_pair_interval_step >>
      disch_then (qspecl_then [`z`, `t`, `ret`, `fuel`, `CT`] mp_tac) >>
      simp[]) >>
  `MEM j code` by
    (qpat_x_assum `code <> []` mp_tac >>
     qpat_x_assum `j = _` mp_tac >>
     TRY (qpat_x_assum `n < LENGTH code` mp_tac) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `code` >> simp[] >>
     Cases_on `n` >> simp[] >> metis_tac[MEM_EL]) >>
  `j = i` by
    (irule o1ContractLowerDloadTheory.lower_dload_inst_supply_control >>
     metis_tac[]) >>
  `code = [i] /\ a2 = a1` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     `i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES` by
       (qpat_x_assum `is_terminator _` mp_tac >>
        qpat_x_assum `j = i` SUBST_ALL_TAC >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        rpt strip_tac >> gvs[is_terminator_def]) >>
     simp[lower_dload_inst_supply_def] >> metis_tac[]) >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n < LENGTH code` mp_tac >>
       qpat_x_assum `code = [i]` SUBST_ALL_TAC >> simp[] >> NO_TAC) >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `AG`, `tn`, `fn`, `i`,
    `s`, `ta`, `ua`, `V`, `U`, `E`, `H`, `BP`, `BH`, `live`, `keys`, `A`,
    `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`, `a2`, `a3`,
    `pre`, `post`, `p`, `code`, `tail`, `bpre`, `bpost`, `qpre`, `qpost`,
    `supports`, `savedkeys`, `s0`, `n`] >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  asm_rewrite_tac [] >> simp[] >>
  qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
  asm_rewrite_tac []
QED

Theorem ld_recursive_block_anchor:
  (^ld_recursive_candidate) vs0 CT stk un gn j t /\
  is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z ==>
  (^ld_recursive_block_zero) vs0 CT stk un gn j t
Proof
  qspec_then `\E astk gstk savedkeys. T` mp_tac ld_recursive_block_anchor_witness >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

val ld_recursive_block_goal =
  let val (v0::ct::rest, body) = strip_forall (List.nth(ld_recursive_clause_goals,2))
  in subst [v0 |-> mk_var("vs0", type_of v0),
            ct |-> mk_var("CT", type_of ct)]
       (list_mk_forall (rest, body))
  end;

val ld_recursive_block_anchor_goal =
  let
    val (args,body) = strip_forall ld_recursive_block_goal
    val (prem,post) = dest_imp body
    val target = List.last (snd(strip_comb post))
    val post' = subst [ld_recursive_candidate |-> ld_recursive_post_anchor] post
  in list_mk_forall(args,mk_imp(mk_conj(prem,mk_comb(mk_var("Q", ``:venom_state -> bool``),target)),post')) end;

val ld_recursive_block_witness_anchor_goal =
  let
    val (args,body) = strip_forall ld_recursive_block_goal
    val (prem,post) = dest_imp body
    val target = List.last (snd(strip_comb post))
    val prem' = subst [ld_recursive_candidate |-> ld_recursive_block_witness_candidate] prem
    val post' = subst [ld_recursive_candidate |-> ld_recursive_singleton_witness_post] post
  in list_mk_forall(args,mk_imp(mk_conj(prem',
       mk_comb(mk_var("Q", ``:venom_state -> bool``),target)),post')) end;

val ld_block_witness_header = ``
  !R Q.
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_block_witness_anchor_goal``;

Theorem ld_recursive_block_clause_witness_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_block_witness_header)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(\s. o1_initial_state_ok s /\ _) vs0`
    (strip_assume_tac o BETA_RULE) >>
  rpt gen_tac >> strip_tac >>
  drule_all ld_recursive_block_anchor_witness >>
  qpat_x_assum `(\vs0 CT projected_stk un gn j t. _) _ _ _ _ _ _ _` kall_tac >>
  BETA_TAC >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n = 0` SUBST1_TAC >> simp[] >> NO_TAC) >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved") >>
  qpat_x_assum `inst = i` SUBST_ALL_TAC >>
  qpat_x_assum `s = ta` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `tn = ua` (SUBST_ALL_TAC o SYM) >>
  `?plo. ptr_discipline plo CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_src_inv_def] >> metis_tac[]) >>
  `opaque_use_ok fn'` by
    (qpat_assum `o1_ctx_shape CS`
       (strip_assume_tac o SRULE [o1PassContractTheory.o1_ctx_shape_def,
          o1PassContractTheory.o1_fn_shape_def, EVERY_MEM]) >>
     first_x_assum (qspec_then `fn'` mp_tac) >>
     simp[unitShapeDefsTheory.fn_shape_ok_def] >> metis_tac[]) >>
  `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
    metis_tac[ld_successful_terminator_branch] >>
  `ld_frame_data V U E L H AP BP AG BH tn' tn s'' s` by
    metis_tac[ld_normal_data_frame] >>
  `U = {v | MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v}` by simp[] >>
  qpat_x_assum `U = {v | MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v}` SUBST_ALL_TAC >>
  drule_all ld_reachable_jump_backward >>
  disch_then (qspec_then `fuel` strip_assume_tac) >>
  `ld_normal_data CS fn' V {v | MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v}
    lo E L H AP BP AG BH tn' tn (jump_to lbl s'') (jump_to lbl s)
    astk live keys (32 * SUM (MAP CARD suspended)) A suspended gstk f` by
    (rewrite_tac[ld_normal_data_jump] >> asm_rewrite_tac[]) >>
  `s' = jump_to lbl s` by metis_tac[] >>
  `enters_block fn (jump_to lbl s) s1` by metis_tac[] >>
  `s'.vs_current_bb = (jump_to lbl s'').vs_current_bb /\
   s'.vs_prev_bb = (jump_to lbl s'').vs_prev_bb` by simp[venomStateTheory.jump_to_def] >>
  `!bb i v. MEM bb fn'.fn_blocks /\ MEM i bb.bb_instructions /\
    MEM (Var v) i.inst_operands ==> v IN V` by
    (qpat_assum `V = set (fn_ir_vars fn')` SUBST1_TAC >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> rpt strip_tac >>
     irule ld_original_operand_support >> goal_assum (drule_at Any) >>
     simp[fn_insts_def, o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[]) >>
  `{v | MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v} =
    {v | v IN V /\ ~retpc_var fn' v}` by
    (qpat_assum `V = set (fn_ir_vars fn')` SUBST1_TAC >> simp[NoAsms]) >>
  `(jump_to lbl s'').vs_current_bb = (jump_to lbl s).vs_current_bb /\
   (jump_to lbl s'').vs_prev_bb = (jump_to lbl s).vs_prev_bb` by
    simp[venomStateTheory.jump_to_def] >>
  drule_all ld_normal_data_entry_backward >> strip_tac >>
  `wf_function fn'` by
    (qpat_assum `o1_ctx_shape CS`
       (strip_assume_tac o SRULE [o1PassContractTheory.o1_ctx_shape_def,
          o1PassContractTheory.o1_fn_shape_def, EVERY_MEM]) >>
     first_x_assum (qspec_then `fn'` mp_tac) >> simp[] >> metis_tac[]) >>
  drule_all ld_wf_enters_block_fetch >> strip_tac >>
  `~vs0.vs_halted` by
    (qpat_assum `o1_initial_state_ok vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_run_state_ok_def,
          unitTransformDefsTheory.o1_initial_state_ok_def]) >>
  `~(jump_to lbl s'').vs_halted` by
    (simp[venomStateTheory.jump_to_def] >>
     metis_tac[ld_annotated_not_halted]) >>
  `ld_annotated_reachable vs0 CS astk k L AP
     (ld_entry_prov fn' (jump_to lbl s'') AG)
     (entry_taint_vars fn' (jump_to lbl s'') tn') fn' inst s1'` by
    (irule ld_annotated_reachable_block >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  `lower_dload_blocks_supply fa fn'.fn_blocks = (fn.fn_blocks,fb)` by
    (qpat_assum `lower_dload_function_supply fa fn' = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_function_supply_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  drule_all lower_dload_blocks_supply_lookup_forward >> strip_tac >>
  drule_all lower_dload_blocks_supply_selected_prefix >> strip_tac >>
  rename1 `lower_dload_block_supply ac bc = (bb'',ad)` >>
  `bc = bb'` by
    (qpat_x_assum `lookup_block s1'.vs_current_bb fn'.fn_blocks = SOME bc` mp_tac >>
     qpat_x_assum `lookup_block s1'.vs_current_bb fn'.fn_blocks = SOME bb'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  qpat_x_assum `bc = bb'` SUBST_ALL_TAC >>
  `s1'.vs_inst_idx = phi_prefix_length bb'.bb_instructions` by
    (qpat_assum `enters_block fn' _ s1'` mp_tac >>
     qpat_assum `lookup_block s1'.vs_current_bb fn'.fn_blocks = SOME bb'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[enters_block_def] >> rpt strip_tac >>
     drule eval_phis_only_updates_vs_vars >>
     disch_then (mp_tac o Q.AP_TERM `\s. s.vs_current_bb`) >>
     simp[] >> strip_tac >> fs[] >> gvs[]) >>
  `?post0. bb'.bb_instructions =
       TAKE s1'.vs_inst_idx bb'.bb_instructions ++ inst::post0` by
    (qpat_assum `get_instruction bb' s1'.vs_inst_idx = SOME inst` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[get_instruction_def] >> strip_tac >>
     qexists_tac `DROP (SUC s1'.vs_inst_idx) bb'.bb_instructions` >>
     metis_tac[rich_listTheory.TAKE_DROP_SUC]) >>
  `lower_dload_insts_supply ac bb'.bb_instructions =
     (bb''.bb_instructions,ad)` by
    (qpat_assum `lower_dload_block_supply ac bb' = (bb'',ad)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_block_supply_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  drule o1LowerDloadJointEntryTheory.ld_supply_phi_boundary >> strip_tac >>
  `?entrycode nexts entrytail.
     lower_dload_inst_supply ac inst = (entrycode,nexts) /\
     lower_dload_insts_supply nexts post0 = (entrytail,ad) /\
     bb''.bb_instructions = TAKE s1'.vs_inst_idx bb'.bb_instructions ++ entrycode ++ entrytail` by
    (`lower_dload_insts_supply ac (TAKE s1'.vs_inst_idx bb'.bb_instructions) =
        (TAKE s1'.vs_inst_idx bb'.bb_instructions,ac)` by metis_tac[] >>
     pop_assum mp_tac >>
     qpat_assum `lower_dload_insts_supply ac bb'.bb_instructions = _` mp_tac >>
     qpat_assum `bb'.bb_instructions = TAKE _ _ ++ inst::post0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     qpat_x_assum `lower_dload_insts_supply ac bb'.bb_instructions = _` mp_tac >>
     qpat_assum `bb'.bb_instructions = TAKE _ _ ++ inst::post0` SUBST1_TAC >>
     disch_then (strip_assume_tac o MATCH_MP o1ContractLowerDloadTheory.lower_dload_insts_supply_append) >>
     `lower_dload_insts_supply ac (TAKE s1'.vs_inst_idx bb'.bb_instructions) =
        (TAKE s1'.vs_inst_idx bb'.bb_instructions,ac)` by metis_tac[] >>
     gvs[] >>
     qpat_x_assum `lower_dload_insts_supply ac (inst::post0) = _`
       (strip_assume_tac o SRULE [Once lower_dload_insts_supply_def, AllCaseEqs()]) >>
     qpat_assum `bb'.bb_instructions = _`
       (fn th => once_rewrite_tac[GSYM th]) >>
     qexistsl_tac [`out`,`s1`,`outs`] >> simp[]) >>
  `s1'.vs_inst_idx < LENGTH bb'.bb_instructions` by
    (qpat_assum `get_instruction bb' s1'.vs_inst_idx = SOME inst` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[get_instruction_def] >> metis_tac[]) >>
  `LENGTH (TAKE s1'.vs_inst_idx bb'.bb_instructions) = s1'.vs_inst_idx` by
    (qpat_assum `s1'.vs_inst_idx < LENGTH bb'.bb_instructions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[LENGTH_TAKE]) >>
  `lower_dload_insts_supply ac (TAKE s1'.vs_inst_idx bb'.bb_instructions) =
    (TAKE s1'.vs_inst_idx bb'.bb_instructions,ac)` by metis_tac[] >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb''` by metis_tac[] >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_assum `lower_dload_function_supply fa fn' = (fn,fb)` mp_tac >>
     qpat_assum `wf_function fn'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     fs[venomWfTheory.wf_function_def]) >>
  `get_instruction bb'' s1.vs_inst_idx = SOME inst'` by
    (qpat_assum `ALL_DISTINCT (fn_labels fn)` mp_tac >>
     qpat_assum `active_inst fn inst' s1` mp_tac >>
     qpat_assum `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb''` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[active_inst_def] >>
     `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` by
       (irule MEM_lookup_block >> fs[fn_labels_def]) >>
     gvs[get_instruction_def]) >>
  Cases_on `in_revert_forward fn' s1'`
  >- (BETA_TAC >> disj2_tac >>
      irule (BETA_RULE ld_recursive_configured_revert_exceptional) >>
      goal_assum (drule_at (Pat `fn_pass_step _ _ _ _ _ _`)) >>
      goal_assum (drule_at (Pat `lower_dload_insts_supply _ (TAKE _ _) = _`)) >>
      goal_assum (drule_at (Pat `lower_dload_blocks_supply _ _ = _`)) >>
      goal_assum (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
      qexists_tac `post'` >> rpt conj_tac >> metis_tac[]) >>
  `entrycode <> []` by metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty] >>
  `inst' = HD entrycode` by
    (qpat_assum `get_instruction bb'' s1.vs_inst_idx = SOME inst'` mp_tac >>
     qpat_assum `bb''.bb_instructions = TAKE _ _ ++ entrycode ++ entrytail` mp_tac >>
     qpat_assum `LENGTH (TAKE s1'.vs_inst_idx bb'.bb_instructions) = _` mp_tac >>
     qpat_assum `s1'.vs_inst_idx = s1.vs_inst_idx` mp_tac >>
     qpat_assum `entrycode <> []` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     rpt strip_tac >>
     qmatch_asmsub_abbrev_tac `LENGTH pref = s1'.vs_inst_idx` >>
     Cases_on `entrycode` >> gvs[get_instruction_def, EL_APPEND2] >>
     qpat_x_assum `LENGTH pref = _` (fn th => rewrite_tac[GSYM th]) >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >>
     simp[NoAsms, EL_APPEND2]) >>
  disj1_tac >>
  qexistsl_tac [`astk`,`gstk`,`k`,`L`,`AP`,
    `ld_entry_prov fn' (jump_to lbl s'') AG`,
    `entry_taint_vars fn' (jump_to lbl s'') tn'`,`fn'`,`inst`,`s1'`,`s1`,
    `entry_taint_vars fn (jump_to lbl s) tn`,`V`,
    `{v | v IN V /\ ~retpc_var fn' v}`,`E`,`H`,`BP`,
    `ld_entry_prov fn (jump_to lbl s) BH`,`live`,`keys`,`A`,`suspended`,`f`,
    `fa`,`fb`,`bb'`,`bb''`,`ac`,`ac`,`nexts`,`ad`,
    `TAKE s1'.vs_inst_idx bb'.bb_instructions`,`post0`,
    `TAKE s1'.vs_inst_idx bb'.bb_instructions`,`entrycode`,`entrytail`,
    `pre'`,`post'`,`gp`,`gt`,`supports`,`savedkeys`,`s0`,`0`] >>
  (reverse conj_tac >-
    (drule_all ld_source_history_after_entry >> disch_then ACCEPT_TAC)) >>
  (reverse conj_tac >- first_assum ACCEPT_TAC) >>
  (reverse conj_tac >- first_assum ACCEPT_TAC) >>
  rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  TRY (asm "saved" mp_tac >> simp[NoAsms] >> NO_TAC) >>
  TRY (qpat_assum `{v | MEM v (fn_ir_vars fn') /\ ~retpc_var fn' v} = _`
        (fn th => pure_rewrite_tac[GSYM th]) >> first_assum ACCEPT_TAC) >>
  qpat_assum `s' = jump_to lbl s` (fn th => pure_rewrite_tac[th]) >>
  simp[NoAsms] >>
  FIRST [first_assum ACCEPT_TAC,
    sym_tac >> first_assum ACCEPT_TAC,
    (qpat_assum `s1'.vs_inst_idx = s1.vs_inst_idx` mp_tac >>
     qpat_assum `LENGTH (TAKE s1'.vs_inst_idx bb'.bb_instructions) = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> NO_TAC),
    (qexistsl_tac [`cpre`,`cpost`,`gpre`,`gpost`,`observed`,`out`] >>
     pure_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     rpt conj_tac >> first_assum ACCEPT_TAC)]
QED

val ld_block_anchor_header = ``
  !Q.
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_block_anchor_goal``;

Theorem ld_recursive_block_clause_anchor_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_block_anchor_header)
Proof
  gen_tac >> qspecl_then [`\E astk gstk savedkeys. T`, `Q`]
    mp_tac ld_recursive_block_clause_witness_static >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >>
  disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
  rpt (ho_match_mp_tac MONO_ALL >> gen_tac) >>
  ho_match_mp_tac MONO_IMP >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val ld_block_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_block_goal``;

Theorem ld_recursive_block_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_block_header)
Proof
  qspec_then `\s. T` mp_tac ld_recursive_block_clause_anchor_static >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

Theorem ld_recursive_block_clause:
  ^ld_block_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_block_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

(* Completion restriction extracted from the operational normal alternative. *)
val ld_recursive_bytes_complete =
  let
    val (args,body) = strip_abs ld_recursive_candidate
    val (normal,_) = dest_disj body
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n"
    val i = named "i"
    val code = named "code"
  in list_mk_abs(args,list_mk_exists(ws,
       list_mk_conj [b, ``^i.inst_opcode = DLOADBYTES``,
                     ``SUC ^n = LENGTH ^code``])) end;

val ld_recursive_bytes_witness_complete =
  let val (args,b) = strip_abs ld_recursive_bytes_complete
  in list_mk_abs(args,ld_retain_saved_normal b) end;

fun ld_bytes_witness_formula post = ``
  !R Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_bytes_witness_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

val ld_bytes_witness_header = ld_bytes_witness_formula ld_recursive_ordinary_witness_post;
val ld_bytes_stopped_header = ld_bytes_witness_formula ld_recursive_singleton_witness_post;

Theorem ld_recursive_bytes_next_witness_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_bytes_stopped_header)
Proof
  rpt gen_tac >> BETA_TAC >> strip_tac >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved") >>
  `inst_wf i` by metis_tac[ld_annotated_inst_wf] >>
  `?dst off sz. i.inst_operands = [dst;off;sz] /\ i.inst_outputs = []` by
    (qpat_assum `inst_wf i` mp_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  `LENGTH code = 2` by
    (qpat_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` mp_tac >>
     qpat_assum `i.inst_operands = [dst;off;sz]` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_inst_supply_def, LET_THM, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
  `n = 1` by decide_tac >>
  TRY (qpat_x_assum `n = 0` mp_tac >>
       qpat_assum `n = 1` mp_tac >> simp[NoAsms] >> NO_TAC) >>
  `?a c av. code = [a;c] /\ a.inst_opcode = ADD /\
      a.inst_operands = [off;Label "code_end"] /\ a.inst_outputs = [av] /\
      c.inst_opcode = CODECOPY /\ c.inst_operands = [dst;Var av;sz] /\
      c.inst_outputs = [] /\ av NOTIN set a1.irs_used_vars` by
    (qpat_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` mp_tac >>
     qpat_assum `i.inst_operands = [dst;off;sz]` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_inst_supply_def, AllCaseEqs()] >> rpt strip_tac >>
     imp_res_tac irSupplyTheory.fresh_ir_var_contract >> gvs[] >> metis_tac[]) >>
  `ld_target_prefix CT code ta ua (SUC n)
     (z with vs_inst_idx := SUC t.vs_inst_idx) (step_taint j t z un)` by
    (qpat_assum `ld_target_prefix CT code ta ua n t un` mp_tac >>
     qpat_assum `j = EL n code` mp_tac >>
     qpat_assum `step_inst fuel CT j t = OK z` mp_tac >>
     qpat_assum `n < LENGTH code` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     gvs[] >> metis_tac[ld_target_prefix_rules]) >>
  `MEM fn observed.cu_context.ctx_functions /\ ir_supply_covers_unit fa observed` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.fn_pass_step_def,
       venomFnScheduleRunnerTheory.lookup_unique_function_def, AllCaseEqs()] >>
     rpt strip_tac >>
     `MEM fn (FILTER (\f. f.fn_name = fn.fn_name)
        observed.cu_context.ctx_functions)` by simp[] >> gvs[MEM_FILTER]) >>
  `!v. v IN V ==> MEM v fa.irs_used_vars` by
    (qpat_assum `ir_supply_covers_unit fa observed` mp_tac >>
     qpat_assum `MEM fn observed.cu_context.ctx_functions` mp_tac >>
     qpat_assum `V = set (fn_ir_vars fn)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
       venomFnScheduleRunnerTheory.list_subset_def, irSupplyTheory.unit_ir_vars_def,
       EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `!v. v IN V ==> MEM v a1.irs_used_vars` by
    (qpat_assum `lower_dload_blocks_supply fa bpre = _`
       (mp_tac o MATCH_MP ld_blocks_supply_used_vars_mono) >>
     qpat_assum `lower_dload_insts_supply a0 pre = _`
       (mp_tac o MATCH_MP ld_insts_supply_used_vars_mono) >>
     qpat_assum `!v. v IN V ==> MEM v fa.irs_used_vars` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> metis_tac[]) >>
  `av NOTIN V` by metis_tac[] >>
  `av NOTIN U` by
    (qpat_assum `av NOTIN V` mp_tac >>
     qpat_assum `U = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[] >> metis_tac[]) >>
  `raw_reachable vs0 CS fn i s` by
    (irule ld_frame_reachable_raw >> drule ld_annotated_erasure >> metis_tac[]) >>
  `dload_offset_ok CS fn i s` by
    (qpat_assum `mem_inv dload_offset_ok CS vs0` mp_tac >>
     qpat_assum `raw_reachable vs0 CS fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[unitMemInvTheory.mem_inv_raw_reachable]) >>
  `code_layout_valid s` by
    (irule o1LowerDloadSuppliedSegmentResourcesTheory.ld_raw_code_layout >>
     goal_assum (drule_at Any) >>
     fs[o1PassContractTheory.o1_run_state_ok_def]) >>
  `FDOM AG SUBSET V` by
    (drule_all lowerDloadProvenanceSupportTheory.ld_annotated_prov_ir_vars >>
     qpat_assum `V = set (fn_ir_vars fn)` SUBST1_TAC >> simp[]) >>
  `!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)` by
    (drule ld_normal_data_frame >> metis_tac[lowerDloadCoverageInvariantTheory.ld_frame_data_provenance]) >>
  `av NOTIN FDOM BH` by
    (qpat_assum `!v. ld_owned_selection E _ _` (qspec_then `av` mp_tac) >>
     qpat_assum `FDOM AG SUBSET V` mp_tac >>
     qpat_assum `av NOTIN V` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lowerDloadPairedBoundaryTheory.ld_owned_selection_def, SUBSET_DEF, FLOOKUP_DEF] >>
     metis_tac[optionTheory.NOT_NONE_SOME]) >>
  `ld_shared_state tn ua s ta` by
    (drule ld_normal_data_frame >>
     metis_tac[lowerDloadCoverageInvariantTheory.ld_frame_data_shared]) >>
  `eval_operand (Label "code_end") ta =
     SOME (n2w (LENGTH s.vs_code - LENGTH s.vs_data_section))` by
    (qpat_assum `ld_shared_state tn ua s ta` mp_tac >>
     qpat_assum `code_layout_valid s` mp_tac >>
     drule ld_normal_data_frame >>
     disch_then (mp_tac o MATCH_MP lowerDloadCoverageInvariantTheory.ld_frame_data_vars) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lowerDloadSharedStateTheory.ld_shared_state_def,
       lowerDloadPairedBoundaryTheory.ld_owned_vars_def,
       lowerDloadDefsTheory.code_layout_valid_def, venomStateTheory.eval_operand_def] >>
     metis_tac[]) >>
  `!v. MEM (Var v) [dst;off;sz] ==> v IN U` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn)` by
       (qpat_assum `active_inst fn i s` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >>
        simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
        metis_tac[EL_MEM]) >>
     `opaque_use_ok fn` by
       (qpat_assum `o1_ctx_shape CS` mp_tac >>
        qpat_assum `CS.ctx_functions = cpre ++ fn::cpost` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
        fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
          o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
     `MEM (Var v) i.inst_operands` by metis_tac[] >>
     `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI /\
      ~MEM i.inst_opcode [RET;RETFMP;DRET]` by simp[] >>
     drule_all ld_original_nonopaque_operand_support >>
     simp[] >> metis_tac[]) >>
  `(!v. dst = Var v ==> v <> av) /\ (!v. sz = Var v ==> v <> av)` by
    (qpat_assum `!v. MEM (Var v) [dst;off;sz] ==> v IN U` mp_tac >>
     qpat_assum `av NOTIN U` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[] >> metis_tac[]) >>
  `post <> []` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = cpre ++ fn::cpost` mp_tac >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `bb.bb_instructions = pre ++ i::post` mp_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `wf_function fn` by fs[o1PassContractTheory.o1_ctx_shape_def,
       o1PassContractTheory.o1_fn_shape_def, EVERY_MEM] >>
     `bb_well_formed bb` by metis_tac[wf_function_def,lookup_block_MEM] >>
     Cases_on `post` >> gvs[bb_well_formed_def,LAST_APPEND,is_terminator_def]) >>
  Cases_on `post` >- gvs[] >>
  rename1 `bb.bb_instructions = pre ++ i::i'::rest` >>
  Cases_on `lower_dload_inst_supply a2 i'` >>
  rename1 `lower_dload_inst_supply a2 i' = (nextcode,nexta)` >>
  Cases_on `lower_dload_insts_supply nexta rest` >>
  rename1 `lower_dload_insts_supply nexta rest = (nexttail,enda)` >>
  `tail = nextcode ++ nexttail /\ enda = a3` by
    (qpat_assum `lower_dload_insts_supply a2 (i'::rest) = _`
       (mp_tac o PURE_REWRITE_RULE [Once lower_dload_insts_supply_def]) >>
     simp[] >> strip_tac >> simp[]) >>
  `lower_dload_insts_supply nexta rest = (nexttail,a3)` by metis_tac[] >>
  `lower_dload_inst_supply a1 i = ([a;c],a2)` by metis_tac[] >>
  `ld_target_prefix CT [a;c] ta ua (SUC (SUC 0))
     (z with vs_inst_idx := SUC t.vs_inst_idx) (step_taint j t z un)` by
    (qpat_assum `ld_target_prefix CT code ta ua (SUC n) _ _` mp_tac >>
     qpat_assum `code = [a;c]` mp_tac >> qpat_assum `n = 1` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  drule_all lowerDloadCoverageBytesTheory.ld_configured_bytes_next_backward >>
  disch_then (qspec_then `fuel` (qx_choose_then `zs` strip_assume_tac)) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks)` by
    (drule o1_ctx_shape_distinct_block_labels >>
     disch_then (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     impl_tac >- simp[] >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (mp_tac o CONJUNCT1) >>
     pure_rewrite_tac [fn_labels_def] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `zs.vs_current_bb = s.vs_current_bb /\ zs.vs_prev_bb = s.vs_prev_bb` by
    (qpat_assum `step_inst fuel CS i s = OK zs` mp_tac >>
     qpat_assum `i.inst_opcode = DLOADBYTES` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule step_preserves_control_flow >> simp[is_terminator_def]) >>
  drule_all lowerDloadNormalBytesTheory.ld_bytes_normal_data_backward >>
  disch_then (qspec_then `fuel` (qx_choose_then `zs2` strip_assume_tac)) >>
  `z.vs_current_bb = s.vs_current_bb /\ z.vs_prev_bb = s.vs_prev_bb` by
    (qpat_assum `(z with vs_inst_idx := _) with <|vs_memory := _; vs_vars := _; vs_inst_idx := _|> = ta`
       (fn th => mp_tac (AP_TERM ``\v:venom_state. (v.vs_current_bb,v.vs_prev_bb)`` th)) >>
     simp[] >> metis_tac[]) >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by
    (simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `j' = HD nextcode` by
    (qpat_assum `active_inst gn j' _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- asm_rewrite_tac []) >>
     qpat_assum `active_inst gn (HD nextcode) _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- asm_rewrite_tac []) >> metis_tac[]) >>
  `nextcode <> []` by metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty] >>
  `active_inst fn i' (zs with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[lowerDloadProvenanceSupportTheory.ld_annotated_active_inst] >>
  `lookup_block ta.vs_current_bb (bpre ++ bb::bpost) = SOME bb` by
    metis_tac[] >>
  Cases_on `in_revert_forward fn (zs with vs_inst_idx := SUC s.vs_inst_idx)`
  >- suspend "revert_successor" >>
  disj1_tac >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `AG`,
    `step_taint i s zs tn`, `fn`, `i'`,
    `zs with vs_inst_idx := SUC s.vs_inst_idx`,
    `z with vs_inst_idx := SUC t.vs_inst_idx`, `step_taint j t z un`,
    `V`, `U`, `E`, `H`, `BP`, `BH`, `live`, `keys`,
    `A`, `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a2`,
    `nexta`, `a3`, `pre ++ [i]`, `rest`, `p ++ [a;c]`, `nextcode`,
    `nexttail`, `bpre`, `bpost`, `qpre`, `qpost`, `supports`, `savedkeys`,
    `s0`, `0`] >>
  reverse conj_tac
  >- (`lookup_block zs.vs_current_bb fn.fn_blocks = SOME bb` by
        (qpat_assum `zs.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
         first_assum ACCEPT_TAC) >>
      `~(pure_decode_opcode i.inst_opcode \/
         MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def] >>
      drule_all ld_source_history_after_next >> disch_then ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  asm "saved" (fn th => asm_rewrite_tac [th]) >>
  conj_tac
  >- (qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
      asm_rewrite_tac []) >>
  simp[GSYM APPEND_ASSOC] >>
  metis_tac[]
QED

Resume ld_recursive_bytes_next_witness_static[revert_successor]:
  `lookup_block (zs with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb
     fn.fn_blocks = SOME bb` by
    (simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `lower_dload_insts_supply a0
     (TAKE (zs with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx
        bb.bb_instructions) = (p ++ [a;c],a2)` by
    (simp_tac (srw_ss()) [] >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `get_instruction gb (z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = SOME j'` by
    (simp[get_instruction_def, EL_APPEND2] >>
     Cases_on `nextcode` >- metis_tac[] >> simp[EL_APPEND2, EL_APPEND1]) >>
  disj2_tac >>
  irule (BETA_RULE ld_recursive_configured_revert_exceptional) >>
  goal_assum (drule_at Any) >>
  goal_assum (drule_at (Pat `lower_dload_insts_supply _ (TAKE _ _) = _`)) >>
  goal_assum (drule_at (Pat `fn_pass_step _ _ _ _ _ _`)) >>
  goal_assum (drule_at (Pat `lower_dload_blocks_supply _ _ = _`)) >>
  goal_assum (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
  asm_rewrite_tac [] >> metis_tac[]
QED

Finalise ld_recursive_bytes_next_witness_static[local]

Theorem ld_recursive_bytes_next_witness[local]:
  ^ld_bytes_witness_header
Proof
  rpt gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (BETA_RULE ld_singleton_witness_forget) >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_bytes_next_witness_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED
val _ = save_thm ("ld_recursive_bytes_next_witness",
                  ld_recursive_bytes_next_witness);

val ld_bytes_anchor_header = ``
  !Q. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_bytes_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) /\
  Q (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_post_anchor) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_bytes_next_anchor_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_bytes_anchor_header)
Proof
  gen_tac >>
  qspecl_then [`\E astk gstk savedkeys. T`, `Q`] mp_tac ld_recursive_bytes_next_witness_static >>
  BETA_TAC >> simp_tac pure_ss [AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP] >>
  disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val ld_bytes_next_header = ``
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_bytes_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_bytes_next_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_bytes_next_header)
Proof
  qspec_then `\s. T` mp_tac ld_recursive_bytes_next_anchor_static >>
  BETA_TAC >> pure_rewrite_tac [AND_CLAUSES] >> simp[]
QED

Theorem ld_recursive_bytes_next:
  ^ld_bytes_next_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_bytes_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

(* DLOAD COMPLETION AUDIT (diagnostic, not a closure theorem).
   This ledger refers to the OPERATIONAL ld_recursive_candidate rebound above
   (the saved out.fpo_supply=sb equation is absent), not the entry-history quote.
   No theorem, new definition, or additional invariant is asserted here.

   ENVIRONMENT / FIRST RESIDUAL:
   ld_recursive_bytes_next_anchor_static assumes ptr_discipline, o1_ctx_shape,
   o1_run_state_ok, mem_inv dload_offset_ok, callee_first, and the fn_ptr_ok
   family. These are NOT the full resource premises of the existing load
   producer. The frozen theorem additionally supplies
     mem_inv dload_headroom_ok CS vs0
   by o1_src_inv_def. ld_annotated_headroom instantiates this at
     astk,k,L,AP,AG,tn,fn,i,s.
   Thus a load closure using the headroom interface must explicitly take this
   extra environmental projection; it is not a consequence already supplied
   by the bytes theorem's hypothesis list. This is an interface residual,
   not a counterexample to the frozen task statement.

   PRODUCER INPUT LEDGER (CoverageLoad.ld_configured_load_next_backward):
   1. normal_data and source annotated reachability: literal candidate fields,
      with t0=ta, u0=ua and d0=32*SUM(MAP CARD suspended).
   2. ptr_discipline / fn_ptr_ok: environmental premises, unchanged.
   3. DLOAD arity: ld_annotated_inst_wf and inst_wf_def give [off]/[out].
      lower_dload_inst_supply_def then gives code=[a;b;c;d], with the exact
      ALLOCA/ADD/CODECOPY/MLOAD opcodes, operands and outputs in the producer.
      The completed restriction forces n=3; n=0 is impossible.
   4. off support: ld_original_nonopaque_operand_support, using opaque_use_ok
      projected from o1_ctx_shape and MEM i (fn_insts fn), gives off=Var v ==> v IN U.
      out IN V: ld_original_output_support. out IN U additionally uses the
      writer clause of retpc_shape_ok_def from source shape: a DLOAD writer
      cannot write a retpc variable (allowed writers are RETPC_PARAM/ASSIGN/PHI).
      Operand support alone does NOT establish the output condition.
   5. fresh av,bv: fn_pass_step_def gives membership of fn in observed and
      ir_supply_covers_unit fa observed; expanding the covers predicates
      restricts this to ir_supply_covers_fn fa fn. Reservation monotonicity
      through bpre/pre and fresh_ir_var_contract yield av<>bv and av,bv NOTIN V,
      hence NOTIN U. As in bytes-next, ld_annotated_prov_ir_vars gives
      FDOM AG SUBSET V; ld_frame_data_provenance and ld_owned_selection_def
      then give av,bv NOTIN FDOM BH. These are filtered BH facts, not assertions
      about the raw target provenance.
   6. prefix: append the actual last successful target step by
      ld_target_prefix_rules, obtaining length-four prefix at
        tplus = z with vs_inst_idx := SUC t.vs_inst_idx,
        uplus = step_taint j t z un.
      This uses the last actual j=EL 3 code; no source run is guessed.
   7. offset/layout/code_end: same interfaces as bytes-next:
      ld_annotated_erasure -> ld_frame_reachable_raw -> mem_inv_raw_reachable;
      ld_raw_code_layout with o1_run_state_ok; shared environment and owned
      definedness plus eval_operand_def for Label "code_end" at ta.
   8. a.inst_id IN keys: lower_dload_configured_scratch_member, instantiated
      at fa,fn,gn,fb,bpre,bb,bpost,qpre,a0,gb,a3,pre,i,post,p,a1,code,a2,
      using ir_supply_covers_fn fa fn from item 5 and a=HD code.
   9. STRICT FRONTIER: ld_normal_data_geometry supplies the account.
      Candidate LIST_REL tails, mapped through ld_erase_frame, give the saved
      CARD bounds over MAP ld_erase_frame astk. With item 8, source origin,
      callee_first and the EXTRA headroom projection, use
      ld_configured_scratch_headroom at q=a.inst_id, ss=suspended, s=s, t=ta.
      Its FLOOKUP ta.vs_allocas q=NONE condition is equivalent to q NOTIN A
      by ld_alloc_account_scratch_absent. This supplies BOTH strict bounds
      required by the producer. Cached case q IN A needs only ta.next<dimword;
      fresh case q NOTIN A needs ta.next+32<dimword, not merely <=.
  10. UNMATCHED GEOMETRY INPUT:
        allocas_non_overlapping ta /\ alloca_next_valid ta.
      These are explicit CoverageLoad and NormalLoad premises. The candidate
      has allocas_from f ta, frame/stack bounds and an allocation account,
      but no alloca_inv ta or target reachability conjunct. The account gives
      scratch sizes and domain, not scratch endpoint/disjointness geometry.
      ld_annotated_alloca_inv supplies SOURCE geometry at s only.
      ld_raw_reachable_alloca_inv would supply target geometry given an
      actual raw_reachable target anchor plus alloca_inv vs0; that anchor is
      NOT among the bytes-style environmental premises or projected NEXT
      induction premises. Successful cached ALLOCA alone is not such a proof.
      Smallest outstanding semantic boundary to resolve before assembly:
        [current normal alternative at anchor s,ta; actual CT configuration]
          ==> allocas_non_overlapping ta /\ alloca_next_valid ta.
      This is a requested interface shape, NOT a proved implication; review
      must decide whether target geometry needs separate induction threading
      or can be derived by a narrower existing invariant. No candidate change
      is made in this diagnostic.
  11. next configured instruction: source well-formed block and nonterminating
      DLOAD imply post<>[] exactly as in bytes-next. Split post=i'::rest and
      split its supply to provide next/tail. Candidate supplies all remaining
      block supply/lookups/index hypotheses literally.

   SUCCESSOR OUTPUT LEDGER (conditional on resolving items 9-10):
   CoverageLoad supplies source OK step zs, updated annotated reachability,
   active target HD next and advanced pre++[i], p++code/index equations.
   normal_data updates only AG to ld_set_prov AG [out] NONE, BH to
   ld_set_prov (ld_set_prov BH [bv] NONE) [out] NONE, source taint and A to
   a.inst_id INSERT A. E,L,H,AP,BP,live,astk,gstk,keys,f,suspended are unchanged.
   FINITE(insert A) follows from account finiteness. CARD(insert A) is NOT
   discharged by the old CARD A bound plus CARD_INSERT alone: use the new
   account's capacity, INSERT A SUBSET keys, CARD_SUBSET and
   lower_dload_configured_cap_bound to bound it by the function DLOAD count.
   This works for cached and fresh cases without counting loop executions.
   Saved tail LIST_REL is unchanged. Source origin is unchanged since fn and
   astk are unchanged. The entire operational ld_recursive_saved clause is
   unchanged: it depends on E and saved witnesses, NOT active AG/BH/A. Thus
   saved parameter envelopes and corrected saved supply certificates reuse
   their literal witnesses; no owner extension or saved-support transport.
   Active envelope is part of the producer's normal_data conclusion already.
   All function/context certificates and bpre/bpost supplies reuse witnesses.
   Control equality uses NormalLoad's restoration record equations (not
   shared_state, which excludes block control); source DLOAD preserves control.
   Distinct target labels identify supplied active j' with HD next as in bytes.
   Non-revert successor packages n=0, ta=tplus, ua=uplus. Revert successor uses
   ld_recursive_configured_revert_entry at advanced TAKE/supply positions,
   again as in bytes-next. No target raw PG/G equality is needed anywhere.

   RESULT: no completed-DLOAD closure is claimed. Two explicit prerequisites
   precede such a theorem: expose the already-available source headroom
   projection in its environment, and resolve target anchor allocation
   geometry. The remaining cardinality and saved-envelope differences have
   existing interfaces as listed above. No additional local load producer
   or duplicate normal_data wrapper is called for by this audit.
*)

(* Conservative refinement for the geometry probe. The old operational quote
   remains unchanged. Validity of ta is inside precisely its old witnesses. *)
val ld_recursive_geometry_candidate = ld_refine_geometry ld_recursive_candidate;

fun ld_geometry_restriction restriction =
  let
    val (args,body) = strip_abs restriction
    val (ws,b) = strip_exists body
    val ta = hd (filter (fn v => fst(dest_var v) = "ta") ws)
    val stk = List.nth(args,2)
    val t = List.last args
  in list_mk_abs(args,list_mk_conj [``alloca_inv ^t``,
       ``!f i st tv. MEM (f,i,st,tv) ^stk ==> alloca_inv st``,
       list_mk_exists(ws,mk_conj(b,``alloca_inv ^ta``))]) end;
val ld_recursive_geometry_ordinary_zero = ld_geometry_restriction ld_recursive_ordinary_zero;

Theorem ld_recursive_geometry_ordinary_input[local]:
  (^ld_recursive_geometry_ordinary_zero) vs0 CT stk un gn j t ==>
  alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
  (^ld_recursive_ordinary_zero) vs0 CT stk un gn j t
Proof
  BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem ld_recursive_post_anchor_geometry[local]:
  alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
  (^(ld_retain_anchor ld_recursive_candidate ``alloca_inv``)) vs0 CT stk un gn j t ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk un gn j t
Proof
  BETA_TAC >> simp[]
QED

Theorem ld_step_next_alloca_inv[local]:
  alloca_inv t /\ step_inst fuel CT j t = OK z ==>
  alloca_inv (z with vs_inst_idx := (idx:num))
Proof
  strip_tac >> drule_all venomMemPropsTheory.alloca_inv_step_inst >>
  simp[venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.allocas_non_overlapping_def,
       venomMemDefsTheory.alloca_next_valid_def]
QED

Theorem ld_recursive_geometry_ordinary_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_geometry_ordinary_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> drule ld_recursive_geometry_ordinary_input >> strip_tac >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspec_then `alloca_inv` mp_tac ld_recursive_ordinary_next_anchor >>
  (impl_tac >- asm_rewrite_tac []) >> disch_tac >>
  irule ld_recursive_post_anchor_geometry >> asm_rewrite_tac []
QED

val ld_recursive_geometry_alloca_zero = ld_geometry_restriction ld_recursive_alloca_zero;
val ld_recursive_geometry_bytes_complete = ld_geometry_restriction ld_recursive_bytes_complete;

Theorem ld_recursive_geometry_alloca_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (^ld_recursive_geometry_alloca_zero) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
   (^ld_recursive_alloca_zero) vs0 CT stk un gn j t` by
    (qpat_x_assum `(^ld_recursive_geometry_alloca_zero) _ _ _ _ _ _ _` mp_tac >>
     BETA_TAC >> ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
     ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
     rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspec_then `alloca_inv` mp_tac ld_recursive_alloca_next_anchor >>
  (impl_tac >- asm_rewrite_tac []) >> disch_tac >>
  irule ld_recursive_post_anchor_geometry >> asm_rewrite_tac []
QED

val ld_geometry_bytes_header = ``
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_geometry_bytes_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_geometry_bytes_next_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_bytes_header)
Proof
  strip_tac >>
  `alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
   (^ld_recursive_bytes_complete) vs0 CT stk un gn j t` by
    (qpat_x_assum `(^ld_recursive_geometry_bytes_complete) _ _ _ _ _ _ _` mp_tac >>
     BETA_TAC >> ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
     ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
     rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspec_then `alloca_inv` mp_tac ld_recursive_bytes_next_anchor_static >>
  (impl_tac >- asm_rewrite_tac []) >> disch_tac >>
  irule ld_recursive_post_anchor_geometry >> asm_rewrite_tac []
QED

Theorem ld_recursive_geometry_bytes_next:
  ^ld_geometry_bytes_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_bytes_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_geometry_exceptional_next:
  alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
  revert_forward_pair bb copypos endpos /\
  copypos <= t.vs_inst_idx /\ t.vs_inst_idx <= endpos /\
  get_instruction bb t.vs_inst_idx = SOME j /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME bb /\
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspec_then `alloca_inv` mp_tac ld_recursive_exceptional_next_anchor >>
  (impl_tac >- asm_rewrite_tac []) >> disch_tac >>
  irule ld_recursive_post_anchor_geometry >> asm_rewrite_tac []
QED

val ld_recursive_geometry_entry_goal =
  let
    val (p, body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses, _) = dest_imp body
    val clause = subst [p |-> ld_recursive_geometry_candidate] (hd(strip_conj clauses))
    val (v0::ct::rest, b) = strip_forall clause
  in subst [v0 |-> mk_var("vs0", type_of v0),
            ct |-> mk_var("CT", type_of ct)] (list_mk_forall(rest,b)) end;

val ld_geometry_entry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_geometry_entry_goal``;

Theorem ld_recursive_geometry_entry_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_entry_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  mp_tac ld_entry_geometry_history_clause_static >>
  (impl_tac >- simp[]) >> BETA_TAC >>
  rpt (FIRST [disch_then ACCEPT_TAC,
              disch_then (ACCEPT_TAC o CONJUNCT2),
              ho_match_mp_tac MONO_OR, ho_match_mp_tac MONO_AND,
              ho_match_mp_tac MONO_EXISTS, ho_match_mp_tac MONO_ALL,
              ho_match_mp_tac MONO_IMP, conj_tac, gen_tac]) >>
  simp[]
QED

Theorem ld_recursive_geometry_entry_clause:
  ^ld_geometry_entry_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_entry_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

Theorem ld_recursive_geometry_forget[local]:
  (^ld_recursive_geometry_candidate) vs0 CT stk un gn j t ==>
  (^ld_recursive_candidate) vs0 CT stk un gn j t
Proof
  BETA_TAC >> disch_then (mp_tac o CONJUNCT2 o CONJUNCT2) >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val ld_recursive_geometry_block_goal =
  let
    val (p, body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses, _) = dest_imp body
    val clause = subst [p |-> ld_recursive_geometry_candidate] (List.nth(strip_conj clauses,2))
    val (v0::ct::rest, b) = strip_forall clause
  in subst [v0 |-> mk_var("vs0", type_of v0),
            ct |-> mk_var("CT", type_of ct)] (list_mk_forall(rest,b)) end;

val ld_geometry_block_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_geometry_block_goal``;

Theorem ld_recursive_geometry_block_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_block_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> rpt gen_tac >> strip_tac >>
  drule ld_recursive_geometry_forget >> disch_tac >>
  `alloca_inv s /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st)` by
    (qpat_assum `(^ld_recursive_geometry_candidate) _ _ _ _ _ _ _`
       (mp_tac o BETA_RULE) >>
     disch_then (fn th => assume_tac (CONJUNCT1 th) >>
                         assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
     asm_rewrite_tac []) >>
  `alloca_inv s'` by
    (irule venomMemPropsTheory.alloca_inv_step_inst >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any)) >>
  `alloca_inv s1` by
    (qpat_assum `enters_block fn s' s1` mp_tac >>
     qpat_assum `alloca_inv s'` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     rpt strip_tac >> drule ld_enters_block_allocation_fields >> strip_tac >>
     gvs[venomMemDefsTheory.alloca_inv_def,
         venomMemDefsTheory.allocas_non_overlapping_def,
         venomMemDefsTheory.alloca_next_valid_def] >> metis_tac[]) >>
  qspec_then `alloca_inv` mp_tac ld_recursive_block_clause_anchor_static >>
  (impl_tac >- simp[]) >>
  disch_then (qspecl_then [`stk`,`tn`,`fn`,`inst`,`inst'`,`s`,`s'`,`s1`,`fuel`] mp_tac) >>
  (impl_tac >- asm_rewrite_tac []) >> disch_tac >>
  irule ld_recursive_post_anchor_geometry >> asm_rewrite_tac []
QED

Theorem ld_recursive_geometry_block_clause:
  ^ld_geometry_block_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_block_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

val ld_recursive_geometry_inside =
  let
    val (args,body) = strip_abs ld_recursive_geometry_candidate
    val [current,saved,alternatives] = strip_conj body
    val (normal,_) = dest_disj alternatives
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n"
    val code = named "code"
    val restricted = list_mk_exists(ws,mk_conj(b,``SUC ^n < LENGTH ^code``))
  in list_mk_abs(args,list_mk_conj [current,saved,restricted]) end;

Theorem ld_recursive_geometry_prefix_next:
  o1_ctx_shape CS /\
  (^ld_recursive_geometry_inside) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  qspec_then `alloca_inv` mp_tac ld_recursive_anchor_prefix_next >>
  BETA_TAC >>
  (impl_tac >- asm_simp_tac (srw_ss()) []) >>
  disch_tac >>
  (conj_tac
   >- ( `alloca_inv z` by
          metis_tac[venomMemPropsTheory.alloca_inv_step_inst] >>
        qpat_x_assum `alloca_inv z` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
        simp[venomMemDefsTheory.alloca_inv_def,
          venomMemDefsTheory.allocas_non_overlapping_def,
          venomMemDefsTheory.alloca_next_valid_def])) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  disj1_tac >> first_assum ACCEPT_TAC
QED

(* ANCHOR GEOMETRY PROBE LEDGER -- not a global closure assertion.
   ld_recursive_geometry_candidate is a conservative refinement of the
   operational quotation. Forgetting is proved only in the forward direction.
   alloca_inv ta is retained INSIDE the normal existential, whereas actual
   current/saved target validity is external and also applies to revert mode.
   ld_target_prefix_alloca_inv checks forward validity along a prefix; it
   does not invert validity of its endpoint to validity of its anchor.

   Checked: intermediate NEXT retains the SAME ta and its validity, extends
   the same prefix, and advances current validity by alloca_inv_step_inst.
   No memory producer or source simulation is duplicated by this check.

   Checked ENTRY: ld_recursive_geometry_entry_clause shares the original
     entry witness construction, with ta=current entered target state and
     empty projected stack; empty initial allocations prove anchor validity.
   Checked COMPLETED NEXT: ld_recursive_geometry_ordinary_next,
     ld_recursive_geometry_alloca_next and ld_recursive_geometry_bytes_next
     retain the actual successor anchor through a single post-anchor-predicate
     packaging proof per family. Original exported statements instantiate that
     predicate to true; refined wrappers instantiate it to alloca_inv. Thus no
     anchor is recovered from an old existential conclusion, and no semantic
     producer is duplicated. ld_recursive_geometry_load_next below separately
     retains OLD anchor validity and its explicit source-headroom premise.

   Checked BLOCK: ld_recursive_geometry_block_clause shares the original
     jump/PHI/position proof and its single witness packaging via the local
     post-anchor clause. It retains Q(actual entered successor) at phase zero;
     the old clause uses Q=true and geometry uses Q=alloca_inv. Current validity
     advances through the target step and enters_block allocation fields, while
     saved validity is unchanged. The revert branch needs no anchor predicate.

   Remaining constructor obligations for the refined quotation:
   CALL: save the actual target caller state with its current validity; setup
     initializes the new callee allocation map to empty, enters_block preserves
     it. The callee normal anchor is that actual entered state. Existing call
     control/parameter-envelope producers are still required.
   RETURN: saved caller validity and return allocation-field transport supply
     actual returned target state validity (as in TargetValidity); choose that
     state as ta' at n'=0, pop saved validity. Existing matching completed-source
     callee run, output, normal-data and control obligations are NOT proved here.
   Checked exceptional NEXT: ld_recursive_geometry_exceptional_next retains
     actual/saved validity without a normal anchor. The shared exceptional
     proof is independent of the post-anchor predicate. Entry from a configured
     revert pair need not fabricate normal_data.
   Observation consumers may forget geometry using the checked implication;
   observations and global induction remain outstanding.
*)

(* Completion restriction keeps geometry of the old segment anchor. *)
val ld_recursive_geometry_load_complete =
  let
    val (args,body) = strip_abs ld_recursive_geometry_candidate
    val [current,saved,alternatives] = strip_conj body
    val (normal,_) = dest_disj alternatives
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n"
    val i = named "i"
    val code = named "code"
    val restricted = list_mk_exists(ws,
      list_mk_conj [b, ``^i.inst_opcode = DLOAD``,
                      ``SUC ^n = LENGTH ^code``])
  in list_mk_abs(args,list_mk_conj [current,saved,restricted]) end;

fun ld_geometry_retain_saved term =
  let
    val (args,b) = strip_abs term
    val [current,saved,normal] = strip_conj b
  in list_mk_abs(args,list_mk_conj
       [current,saved,ld_retain_saved_normal normal]) end;
val ld_recursive_load_witness_complete =
  ld_geometry_retain_saved ld_recursive_geometry_load_complete;
val ld_recursive_load_witness_candidate =
  let
    val (args,b) = strip_abs ld_recursive_geometry_candidate
    val [current,saved,alts] = strip_conj b
    val (normal,exceptional) = dest_disj alts
  in list_mk_abs(args,list_mk_conj [current,saved,
       mk_disj(ld_retain_saved_normal normal,exceptional)]) end;

fun ld_geometry_load_witness_formula post = ``
  !R. ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_load_witness_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^post) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

val ld_recursive_load_stopped_candidate =
  ld_map_combined_normal ld_stopped_source ld_recursive_load_witness_candidate;
val ld_geometry_load_witness_header =
  ld_geometry_load_witness_formula ld_recursive_load_witness_candidate;
val ld_geometry_load_stopped_header =
  ld_geometry_load_witness_formula ld_recursive_load_stopped_candidate;

Triviality ld_load_stopped_forget:
  (^ld_recursive_load_stopped_candidate) vs0 CT stk un gn j t ==>
  (^ld_recursive_load_witness_candidate) vs0 CT stk un gn j t
Proof
  BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem ld_recursive_geometry_load_next_witness_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_load_stopped_header)
Proof
  gen_tac >> BETA_TAC >> strip_tac >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved") >>
  `inst_wf i` by metis_tac[ld_annotated_inst_wf] >>
  `?off out. i.inst_operands = [off] /\ i.inst_outputs = [out]` by
    (qpat_assum `inst_wf i` mp_tac >>
     qpat_assum `i.inst_opcode = DLOAD` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  `LENGTH code = 4` by
    (qpat_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     qpat_assum `i.inst_opcode = DLOAD` mp_tac >>
     qpat_assum `i.inst_operands = [off]` mp_tac >>
     qpat_assum `i.inst_outputs = [out']` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_inst_supply_def, LET_THM, AllCaseEqs()] >>
     rpt strip_tac >> gvs[]) >>
  `n = 3` by decide_tac >>
  TRY (qpat_x_assum `n = 0` mp_tac >>
       qpat_assum `n = 3` mp_tac >> simp[NoAsms] >> NO_TAC) >>
  `?a b c d av bv. code = [a;b;c;d] /\
      a.inst_opcode = ALLOCA /\ a.inst_operands = [Lit 32w] /\
      a.inst_outputs = [av] /\
      b.inst_opcode = ADD /\ b.inst_operands = [off;Label "code_end"] /\
      b.inst_outputs = [bv] /\
      c.inst_opcode = CODECOPY /\ c.inst_operands = [Var av;Var bv;Lit 32w] /\
      c.inst_outputs = [] /\
      d.inst_opcode = MLOAD /\ d.inst_operands = [Var av] /\
      d.inst_outputs = [out'] /\ av <> bv /\
      av NOTIN set a1.irs_used_vars /\ bv NOTIN set a1.irs_used_vars` by
    (qpat_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     qpat_assum `i.inst_opcode = DLOAD` mp_tac >>
     qpat_assum `i.inst_operands = [off]` mp_tac >>
     qpat_assum `i.inst_outputs = [out']` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lower_dload_inst_supply_def, AllCaseEqs()] >> rpt strip_tac >>
     imp_res_tac irSupplyTheory.fresh_ir_var_contract >> gvs[] >> metis_tac[]) >>
  `ld_target_prefix CT code ta ua (SUC n)
     (z with vs_inst_idx := SUC t.vs_inst_idx) (step_taint j t z un)` by
    (qpat_assum `ld_target_prefix CT code ta ua n t un` mp_tac >>
     qpat_assum `j = EL n code` mp_tac >>
     qpat_assum `step_inst fuel CT j t = OK z` mp_tac >>
     qpat_assum `n < LENGTH code` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     gvs[] >> metis_tac[ld_target_prefix_rules]) >>
  `MEM i (fn_insts fn)` by
    (qpat_assum `active_inst fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `opaque_use_ok fn` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = cpre ++ fn::cpost` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
  `!v. off = Var v ==> v IN U` by
    (rpt strip_tac >>
     `MEM (Var v) i.inst_operands` by metis_tac[MEM] >>
     `i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI /\
      ~MEM i.inst_opcode [RET;RETFMP;DRET]` by simp[] >>
     drule_all ld_original_nonopaque_operand_support >> simp[] >> metis_tac[]) >>
  `out' IN V` by
    (qpat_assum `V = set (fn_ir_vars fn)` SUBST1_TAC >>
     simp[] >> irule ld_original_output_support >>
     qexists_tac `i` >> simp[]) >>
  `retpc_shape_ok fn` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = cpre ++ fn::cpost` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
  `~retpc_var fn out'` by
    (qpat_assum `retpc_shape_ok fn`
       (mp_tac o Q.SPECL [`i`,`out'`] o cj 3 o
        REWRITE_RULE [unitShapeDefsTheory.retpc_shape_ok_def]) >>
     simp[]) >>
  `out' IN U` by
    (qpat_assum `out' IN V` mp_tac >>
     qpat_assum `U = _` mp_tac >>
     qpat_assum `~retpc_var fn out'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  `MEM fn observed.cu_context.ctx_functions /\ ir_supply_covers_unit fa observed` by
    (qpat_assum `fn_pass_step _ _ _ _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.fn_pass_step_def,
       venomFnScheduleRunnerTheory.lookup_unique_function_def, AllCaseEqs()] >>
     rpt strip_tac >>
     `MEM fn (FILTER (\f. f.fn_name = fn.fn_name)
        observed.cu_context.ctx_functions)` by simp[] >> gvs[MEM_FILTER]) >>
  `ir_supply_covers_fn fa fn` by
    (qpat_assum `ir_supply_covers_unit fa observed` mp_tac >>
     qpat_assum `MEM fn observed.cu_context.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
       venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
       venomFnScheduleRunnerTheory.list_subset_def, irSupplyTheory.unit_ir_vars_def,
       irSupplyTheory.unit_ir_inst_ids_def, irSupplyTheory.unit_ir_labels_def,
       EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >> metis_tac[]) >>
  `!v. v IN V ==> MEM v a1.irs_used_vars` by
    (qpat_assum `lower_dload_blocks_supply fa bpre = _`
       (mp_tac o MATCH_MP ld_blocks_supply_used_vars_mono) >>
     qpat_assum `lower_dload_insts_supply a0 pre = _`
       (mp_tac o MATCH_MP ld_insts_supply_used_vars_mono) >>
     qpat_assum `ir_supply_covers_fn fa fn` mp_tac >>
     qpat_assum `V = set (fn_ir_vars fn)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[venomFnScheduleRunnerTheory.ir_supply_covers_fn_def,
       venomFnScheduleRunnerTheory.list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `av NOTIN V /\ bv NOTIN V` by metis_tac[] >>
  `av NOTIN U /\ bv NOTIN U` by
    (qpat_assum `av NOTIN V` mp_tac >>
     qpat_assum `bv NOTIN V` mp_tac >>
     qpat_assum `U = _` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[] >> metis_tac[]) >>
  `FDOM AG SUBSET V` by
    (drule_all lowerDloadProvenanceSupportTheory.ld_annotated_prov_ir_vars >>
     qpat_assum `V = set (fn_ir_vars fn)` SUBST1_TAC >> simp[]) >>
  `!v. ld_owned_selection E (FLOOKUP AG v) (FLOOKUP BH v)` by
    (drule ld_normal_data_frame >>
     metis_tac[lowerDloadCoverageInvariantTheory.ld_frame_data_provenance]) >>
  `!v. v NOTIN V ==> v NOTIN FDOM BH` by
    (gen_tac >> disch_tac >>
     qpat_assum `!v. ld_owned_selection E _ _` (qspec_then `v` mp_tac) >>
     qpat_assum `FDOM AG SUBSET V` mp_tac >>
     qpat_assum `v NOTIN V` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lowerDloadPairedBoundaryTheory.ld_owned_selection_def, SUBSET_DEF, FLOOKUP_DEF] >>
     metis_tac[optionTheory.NOT_NONE_SOME]) >>
  `av NOTIN FDOM BH /\ bv NOTIN FDOM BH` by metis_tac[] >>
  `raw_reachable vs0 CS fn i s` by
    (irule ld_frame_reachable_raw >> drule ld_annotated_erasure >> metis_tac[]) >>
  `dload_offset_ok CS fn i s /\ dload_headroom_ok CS fn i s` by
    (qpat_assum `mem_inv dload_offset_ok CS vs0` mp_tac >>
     qpat_assum `mem_inv dload_headroom_ok CS vs0` mp_tac >>
     qpat_assum `raw_reachable vs0 CS fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[unitMemInvTheory.mem_inv_raw_reachable]) >>
  `code_layout_valid s` by
    (irule o1LowerDloadSuppliedSegmentResourcesTheory.ld_raw_code_layout >>
     goal_assum (drule_at Any) >>
     fs[o1PassContractTheory.o1_run_state_ok_def]) >>
  `ld_shared_state tn ua s ta` by
    (drule ld_normal_data_frame >>
     metis_tac[lowerDloadCoverageInvariantTheory.ld_frame_data_shared]) >>
  `eval_operand (Label "code_end") ta =
     SOME (n2w (LENGTH s.vs_code - LENGTH s.vs_data_section))` by
    (qpat_assum `ld_shared_state tn ua s ta` mp_tac >>
     qpat_assum `code_layout_valid s` mp_tac >>
     drule ld_normal_data_frame >>
     disch_then (mp_tac o MATCH_MP lowerDloadCoverageInvariantTheory.ld_frame_data_vars) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lowerDloadSharedStateTheory.ld_shared_state_def,
       lowerDloadPairedBoundaryTheory.ld_owned_vars_def,
       lowerDloadDefsTheory.code_layout_valid_def, venomStateTheory.eval_operand_def] >>
     metis_tac[]) >>
  `a.inst_id IN keys` by
    (drule_all lower_dload_configured_scratch_member >> simp[]) >>
  drule ld_normal_data_geometry >> strip_tac >>
  `LIST_REL (\a f. CARD a <= LENGTH (FILTER (\ii. ii.inst_opcode = DLOAD)
      (fn_insts f.cf_fn))) suspended (MAP ld_erase_frame astk)` by
    (qpat_assum `LIST_REL _ (A::suspended) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[listTheory.LIST_REL_CONS1, listTheory.LIST_REL_EL_EQN,
       listTheory.EL_MAP, lowerDloadOwnershipTheory.ld_erase_frame_def] >>
     strip_tac >> gvs[listTheory.EL_MAP] >> metis_tac[]) >>
  `ta.vs_alloca_next < dimword (:256) /\
    (FLOOKUP ta.vs_allocas a.inst_id = NONE ==>
      ta.vs_alloca_next + 32 < dimword (:256))` by
    (drule_all ld_configured_scratch_headroom >> simp[]) >>
  `a.inst_id NOTIN A ==> ta.vs_alloca_next + 32 < dimword (:256)` by
    (drule_all lowerDloadAllocationTheory.ld_alloc_account_scratch_absent >> simp[]) >>
  `ta.vs_alloca_next <= dyn_floor CS s /\
    (FLOOKUP ta.vs_allocas a.inst_id = NONE ==>
      ta.vs_alloca_next + 32 <= dyn_floor CS s)` by
    (drule_all ld_configured_scratch_headroom >> simp[]) >>
  `a.inst_id NOTIN A ==> ta.vs_alloca_next + 32 <= dyn_floor CS s` by
    (drule_all lowerDloadAllocationTheory.ld_alloc_account_scratch_absent >> simp[]) >>
  `allocas_non_overlapping ta /\ alloca_next_valid ta` by
    (qpat_assum `alloca_inv ta` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[venomMemDefsTheory.alloca_inv_def]) >>
  `post <> []` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = cpre ++ fn::cpost` mp_tac >>
     qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `bb.bb_instructions = pre ++ i::post` mp_tac >>
     qpat_assum `i.inst_opcode = DLOAD` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `wf_function fn` by fs[o1PassContractTheory.o1_ctx_shape_def,
       o1PassContractTheory.o1_fn_shape_def, EVERY_MEM] >>
     `bb_well_formed bb` by metis_tac[wf_function_def,lookup_block_MEM] >>
     Cases_on `post` >> gvs[bb_well_formed_def,LAST_APPEND,is_terminator_def]) >>
  Cases_on `post` >- gvs[] >>
  rename1 `bb.bb_instructions = pre ++ i::i'::rest` >>
  Cases_on `lower_dload_inst_supply a2 i'` >>
  rename1 `lower_dload_inst_supply a2 i' = (nextcode,nexta)` >>
  Cases_on `lower_dload_insts_supply nexta rest` >>
  rename1 `lower_dload_insts_supply nexta rest = (nexttail,enda)` >>
  `tail = nextcode ++ nexttail /\ enda = a3` by
    (qpat_assum `lower_dload_insts_supply a2 (i'::rest) = _`
       (mp_tac o PURE_REWRITE_RULE [Once lower_dload_insts_supply_def]) >>
     simp[] >> strip_tac >> simp[]) >>
  `lower_dload_insts_supply nexta rest = (nexttail,a3)` by metis_tac[] >>
  `lower_dload_inst_supply a1 i = ([a;b;c;d],a2)` by metis_tac[] >>
  `ld_target_prefix CT [a;b;c;d] ta ua (SUC (SUC (SUC (SUC 0))))
     (z with vs_inst_idx := SUC t.vs_inst_idx) (step_taint j t z un)` by
    (qpat_assum `ld_target_prefix CT code ta ua (SUC n) _ _` mp_tac >>
     qpat_assum `code = [a;b;c;d]` mp_tac >> qpat_assum `n = 3` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  qpat_assum `ld_normal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (mp_then Any mp_tac ld_configured_load_next_backward) >>
  disch_then (drule_at (Pat `ld_target_prefix _ _ _ _ _ _ _`)) >>
  disch_then (fn th =>
    qpat_assum `ld_annotated_reachable _ _ _ _ _ _ _ _ _ _ _`
      (mp_then (Pat `ld_annotated_reachable _ _ _ _ _ _ _ _ _ _ _`) mp_tac th)) >>
  disch_then (drule_at (Pat `lower_dload_block_supply _ _ = _`)) >>
  disch_then (drule_at (Pat `lower_dload_insts_supply _ pre = _`)) >>
  disch_then (drule_at (Pat `lower_dload_inst_supply a1 i = _`)) >>
  disch_then (drule_at (Pat `lower_dload_inst_supply a2 i' = _`)) >>
  disch_then (fn th =>
    qpat_assum `lower_dload_insts_supply a0 pre = (p,a1)`
      (mp_then (Pat `lower_dload_insts_supply a0 _ = _`) mp_tac th)) >>
  disch_then (drule_at (Pat `i.inst_operands = [_]`)) >>
  disch_then (drule_at (Pat `i.inst_outputs = [_]`)) >>
  disch_then (drule_at (Pat `a.inst_outputs = [_]`)) >>
  disch_then (drule_at (Pat `b.inst_outputs = [_]`)) >>
  disch_then (fn th =>
    qpat_assum `lookup_block ta.vs_current_bb gn.fn_blocks = SOME gb`
      (mp_then (Pat `lookup_block ta.vs_current_bb _ = SOME gb`) mp_tac th)) >>
  disch_then (drule_at (Pat `!fn. MEM fn CS.ctx_functions ==> fn_ptr_ok _ fn`)) >>
  disch_then (fn th => qpat_assum `i.inst_operands = [off]`
    (mp_then (Pat `i.inst_operands = [_]`) mp_tac th)) >>
  disch_then (qspec_then `fuel` mp_tac) >>
  (impl_tac >- (qpat_x_assum `saved :- _` kall_tac >> simp[])) >>
  disch_then (qx_choose_then `zs` strip_assume_tac) >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (`alloca_inv z` by metis_tac[venomMemPropsTheory.alloca_inv_step_inst] >>
     qpat_x_assum `alloca_inv z` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[venomMemDefsTheory.alloca_inv_def,
       venomMemDefsTheory.allocas_non_overlapping_def,
       venomMemDefsTheory.alloca_next_valid_def]) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  `zs.vs_current_bb = s.vs_current_bb /\ zs.vs_prev_bb = s.vs_prev_bb` by
    (qpat_assum `step_inst fuel CS i s = OK zs` mp_tac >>
     qpat_assum `i.inst_opcode = DLOAD` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule step_preserves_control_flow >> simp[is_terminator_def]) >>
  `z.vs_current_bb = ta.vs_current_bb /\ z.vs_prev_bb = ta.vs_prev_bb` by
    (qpat_assum `ld_target_prefix CT [a;b;c;d] _ _ _ _ _`
       (mp_then Any mp_tac ld_target_prefix_control) >>
     (impl_tac >- simp[is_terminator_def]) >> simp[]) >>
  `lookup_block (z with vs_inst_idx := SUC t.vs_inst_idx).vs_current_bb
     gn.fn_blocks = SOME gb` by
    (qpat_x_assum `lookup_block ta.vs_current_bb gn.fn_blocks = SOME gb` mp_tac >> simp[]) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks)` by
    (drule o1_ctx_shape_distinct_block_labels >>
     disch_then (mp_tac o SRULE [EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >>
     (impl_tac >- simp[]) >>
     drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     disch_then (mp_tac o CONJUNCT1) >>
     pure_rewrite_tac [fn_labels_def] >>
     disch_then SUBST1_TAC >> simp[]) >>
  `j' = HD nextcode` by
    (qpat_assum `active_inst gn j' _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >>
     qpat_assum `active_inst gn (HD nextcode) _`
       (mp_then (Pat `active_inst _ _ _`) mp_tac ld_active_lookup_el) >>
     disch_then (qspec_then `gb` mp_tac) >>
     (impl_tac >- (conj_tac >> first_assum ACCEPT_TAC)) >> metis_tac[]) >>
  `nextcode <> []` by metis_tac[o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty] >>
  `active_inst fn i' (zs with vs_inst_idx := SUC s.vs_inst_idx)` by
    metis_tac[lowerDloadProvenanceSupportTheory.ld_annotated_active_inst] >>
  Cases_on `in_revert_forward fn (zs with vs_inst_idx := SUC s.vs_inst_idx)`
  >- suspend "revert_successor" >>
  disj1_tac >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `ld_set_prov AG [out'] NONE`,
    `step_taint i s zs tn`, `fn`, `i'`,
    `zs with vs_inst_idx := SUC s.vs_inst_idx`,
    `z with vs_inst_idx := SUC t.vs_inst_idx`, `step_taint j t z un`,
    `V`, `U`, `E`, `H`, `BP`,
    `ld_set_prov (ld_set_prov BH [bv] NONE) [out'] NONE`, `live`, `keys`,
    `a.inst_id INSERT A`, `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a2`,
    `nexta`, `a3`, `pre ++ [i]`, `rest`, `p ++ [a;b;c;d]`, `nextcode`,
    `nexttail`, `bpre`, `bpost`, `qpre`, `qpost`, `supports`, `savedkeys`,
    `s0`, `0`] >>
  reverse conj_tac
  >- (`lookup_block zs.vs_current_bb fn.fn_blocks = SOME bb` by
        (qpat_assum `zs.vs_current_bb = s.vs_current_bb` SUBST1_TAC >>
         first_assum ACCEPT_TAC) >>
      `~(pure_decode_opcode i.inst_opcode \/
         MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
        simp[decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def] >>
      drule_all ld_source_history_after_next >> disch_then ACCEPT_TAC) >>
  reverse conj_tac >- first_assum ACCEPT_TAC >>
  asm "saved" (fn th => asm_rewrite_tac [th]) >>
  (conj_tac
   >- (qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
       asm_rewrite_tac [])) >>
  simp[GSYM APPEND_ASSOC] >>
  (conj_tac >- (qpat_x_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` mp_tac >> simp[])) >>
  qpat_x_assum `saved :- _` kall_tac >>
  `FINITE A /\ LIST_REL (\a g. FINITE a /\
      CARD a <= LENGTH (FILTER (\ii. ii.inst_opcode = DLOAD) (fn_insts g)))
      suspended (MAP (\sf. sf.lf_fn) astk)` by
    (qpat_assum `LIST_REL _ (A::suspended) _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  simp[] >>
  drule_all lowerDloadConfiguredCapsTheory.lower_dload_configured_cap_bound >> strip_tac >>
  `CARD (a.inst_id INSERT A) <= CARD keys` by
    (irule CARD_SUBSET >>
     qpat_assum `ld_alloc_account keys _ A s ta` mp_tac >>
     qpat_assum `a.inst_id IN keys` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[lowerDloadAllocationTheory.ld_alloc_account_def] >> SET_TAC[]) >>
  gvs[] >>
  qpat_x_assum `CARD _ <= _` mp_tac >>
  qpat_x_assum `(if _ then _ else _) <= _` mp_tac >> decide_tac
QED

Resume ld_recursive_geometry_load_next_witness_static[revert_successor]:
  `lookup_block (zs with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb
     fn.fn_blocks = SOME bb` by
    (qpat_x_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` mp_tac >> simp[]) >>
  `lower_dload_insts_supply a0
     (TAKE (zs with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx
        bb.bb_instructions) = (p ++ [a;b;c;d],a2)` by
    (simp_tac (srw_ss()) [] >>
     qpat_assum `bb.bb_instructions = _` SUBST1_TAC >>
     qpat_assum `s.vs_inst_idx = _` SUBST1_TAC >>
     simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG]) >>
  `get_instruction gb (z with vs_inst_idx := SUC t.vs_inst_idx).vs_inst_idx = SOME j'` by
    (simp[get_instruction_def, EL_APPEND2] >>
     Cases_on `nextcode`
     >- (qpat_x_assum `[] <> []` mp_tac >> simp[]) >>
     simp[EL_APPEND2, EL_APPEND1]) >>
  `EVERY (\v. MEM v fa.irs_used_vars) (FLAT (MAP inst_ir_vars bb.bb_instructions))` by
    (`MEM bb fn.fn_blocks` by simp[] >>
     qpat_assum `ir_supply_covers_unit fa observed` mp_tac >>
     qpat_assum `MEM fn observed.cu_context.ctx_functions` mp_tac >>
     qpat_assum `MEM bb fn.fn_blocks` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
       venomFnScheduleRunnerTheory.list_subset_def, irSupplyTheory.unit_ir_vars_def,
       irSupplyTheory.fn_ir_vars_def, lambdify irSupplyTheory.block_ir_vars_def,
       EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[MEM_APPEND, MEM]) >>
  `EVERY (\v. MEM v a0.irs_used_vars) (FLAT (MAP inst_ir_vars bb.bb_instructions))` by
    (qpat_assum `lower_dload_blocks_supply fa bpre = (qpre,a0)`
       (mp_then Any mp_tac ld_blocks_supply_used_vars_mono) >>
     qpat_assum `EVERY _ (FLAT (MAP inst_ir_vars bb.bb_instructions))` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[EVERY_MEM] >> metis_tac[]) >>
  qpat_x_assum `saved :- _` kall_tac >>
  drule_all ld_configured_revert_interval_entry >> strip_tac >>
  disj2_tac >> qexistsl_tac [`gb`, `copypos`, `endpos`] >> gvs[]
QED

Finalise ld_recursive_geometry_load_next_witness_static[local]

Theorem ld_recursive_geometry_load_next_witness[local]:
  ^ld_geometry_load_witness_header
Proof
  rpt gen_tac >> CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (BETA_RULE ld_load_stopped_forget) >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_load_next_witness_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  RULE_L_ASSUM_TAC CONJUNCTS >> rpt conj_tac >> first_assum ACCEPT_TAC
QED
val _ = save_thm ("ld_recursive_geometry_load_next_witness",
                  ld_recursive_geometry_load_next_witness);

val ld_geometry_load_header = ``
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_geometry_load_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_geometry_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_geometry_load_next_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_load_header)
Proof
  qspec_then `\E astk gstk savedkeys. T` mp_tac ld_recursive_geometry_load_next_witness_static >>
  BETA_TAC >> simp_tac pure_ss [AND_CLAUSES, IMP_CLAUSES, FORALL_SIMP] >>
  disch_then (fn th => disch_then (mp_tac o MATCH_MP th)) >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> reverse conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

Theorem ld_recursive_geometry_load_next:
  ^ld_geometry_load_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_load_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* CALL/RETURN compatibility audit (geometry refinement, C2.calls_compatibility).
   These are exact constructor TERMS, not closure theorems. They use the same
   environment as ld_recursive_geometry_block_clause; there is no additional
   completed-run premise, raw target provenance, or anchor reachability premise. *)
val ld_recursive_geometry_call_return_goals =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
    fun select idx =
      let
        val clause = subst [p |-> ld_recursive_geometry_candidate]
          (List.nth(strip_conj clauses,idx))
        val (v0::ct::rest,b) = strip_forall clause
      in subst [v0 |-> mk_var("vs0",type_of v0),
                ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end
  in (select 3, select 4) end;
val (ld_recursive_geometry_call_goal,ld_recursive_geometry_return_goal) =
  ld_recursive_geometry_call_return_goals;

(* Proposed NEXT SEMANTIC BOUNDARY: setup only, not constructor closure.
   The record equations fix the SAME parent witnesses, not independent saved
   displacements. Child entry/PHIs and configured child position follow later.
   This quotation is typechecked; it is deliberately NOT asserted as a theorem.
   No source-success, child-normal-data, or completed-run assumption is hidden. *)
val ld_proposed_call_normal_setup = ``
  lower_dload_function_supply a child = (callee,b) /\
  opaque_use_ok caller /\ MEM ci (fn_insts caller) /\
  ci.inst_opcode = INVOKE /\ decode_invoke ci = SOME (nm,ops) /\
  taint_ok caller tn ci s /\
  V = set (fn_ir_vars caller) /\ U = {v | v IN V /\ ~retpc_var caller v} /\
  ld_normal_data CS caller V U lo E L H AP BP AG BH tn un s t
    astk live keys d A suspended gstk f /\
  sf = <|lf_fn := caller; lf_inst := ci; lf_state := s;
          lf_params := AP; lf_prov := AG; lf_tvar := tn.t_var; lf_local := L|> /\
  tf = <|lf_fn := target_caller; lf_inst := ci; lf_state := t;
          lf_params := BP; lf_prov := BH; lf_tvar := un.t_var; lf_local := H|> /\
  FINITE child_keys /\
  eval_operands ops t = SOME args /\ setup_callee callee args t = SOME cs ==>
  ?sargs ss.
    eval_operands ops s = SOME sargs /\ setup_callee child sargs s = SOME ss /\
    ld_normal_data CS child childV {v | v IN childV /\ ~retpc_var child v}
      lo E FEMPTY FEMPTY (MAP (ld_op_prov AG) ops) (MAP (ld_op_prov BH) ops)
      FEMPTY FEMPTY (tn with t_var := FEMPTY) (un with t_var := FEMPTY)
      ss cs (sf::astk) live child_keys (32 * SUM (MAP CARD (A::suspended)))
      {} (A::suspended) (tf::gstk) t.vs_alloca_next``;

(* PREMISE/CONCLUSION LEDGER (source locations are authoritative interfaces).

   CALL inversion:
   The fourth projected clause supplies INVOKE, decode, target lookup, operand
   evaluation, setup, enters_block and child active_inst. There is no OK step
   premise. ld_recursive_block_anchor therefore cannot be used: its successful
   terminator hypothesis is wrong. Singleton INVOKE inversion is still needed:
   lower_dload_inst_supply_control plus supply definition gives i=j, code=[i],
   a2=a1, n=0, t=ta, un=ua. Strict prefixes cannot contain INVOKE. The exceptional
   interval exclusion must use its copy/ASSIGN/REVERT opcode classification, not
   assume that the existing BLOCK inversion covers CALL.

   Callee lookup:
   lowerDloadIndexedStageEntry:29 lower_dload_stage_lookup_indexed returns the
   source lookup and indexed fn_pass_step/view witness at the actual supply.
   fn_pass_step must still be inverted to the callee supply. No whole-context
   lower_dload_functions_supply certificate can replace these fields.

   Source setup/parameters/frame:
   lowerDloadCallFrameSetup:21 ld_call_frame_setup_backward consumes exactly
   opaque_use_ok, caller membership, INVOKE/decode, source taint_ok and owned
   observable variables. Normal-data frame supplies owned variables/shared_state;
   annotated source taint_ok and context shape supply the remaining facts.
   It returns one sargs/ss, the full child frame_data with empty locals/provenance
   and parameter tables MAP(ld_op_prov AG/BH) ops, and the clean parameter
   envelope. lowerDloadCallParameters:37 additionally returns selection LIST_REL.
   This is NOT yet ld_normal_data. The proposed setup quote above is the first
   unmatched producer: no existing theorem returns that complete conjunction.

   Geometry/memory are ingredients, not alternative independently chosen ss:
   lowerDloadCallBoundaryTest:162 ld_call_entry_geometry_backward returns actual
   source evaluation/setup/entry and child account/frame/stack/floor bounds,
   but no child normal_data or saved certificates. Its outputs must be aligned
   with frame_setup's ss by deterministic setup (and sargs by eval_operands).
   lowerDloadTargetGeometry:66 ld_call_geometry is the geometry-only consumer
   once both setups/entries are known. lowerDloadCallMemory:7 ld_call_entry_memory
   transports bytes under the pushed source live shape, with the SAME E.
   lowerDloadFrameFloor:35 ld_setup_callee_floor gives new floor=t.vs_alloca_next.
   At setup the old target allocation representation becomes bt+sz<=new floor;
   child allocas are empty. Normal strict caps/disjointness/live bounds remain
   with the same live and E; child AG support is vacuous. Masks outside t_var
   are unchanged. Companion gas/noncurrent storage fields require setup
   footprints, not an assumption that frame_data implies them.
   Once setup normal_data exists, lowerDloadNormalEntry:8 is the available PHI
   boundary. It returns ld_entry_prov and entry_taint_vars updates. The CALL rule
   instead keeps FEMPTY provenance/t_var: equality of those updates on setup's
   empty variable store still needs checking. No closure is inferred here.

   Push bookkeeping:
   sf/tf are the fixed records in the proposed quote. New saved head is the
   parent ld_saved_embedded at d,A; its parameter-envelope is the EXACT disjunction
   in ld_normal_data_envelope, not the clean child envelope. The nine saved slice
   equalities are call_ctx, tx_ctx, block_ctx, prev_hashes, code, data_section,
   fmp, call_entry_fmp, initial_fmp (candidate lines 122-130). All come from
   parent shared_state. Head annotation/origin/configured INVOKE is the phase-zero
   parent witness; tail q becomes SUC q, DROP tail-charge arithmetic is unchanged.
   Child A={}, suspended=A::suspended and supports/key lists push caller values.
   Allocation validity is separate: save alloca_inv t from refined premise;
   setup empties allocas, alloca_inv_empty plus enters_block allocation fields
   gives valid actual child anchor. TargetValidity:9/37 independently checks
   active/saved validity, but does not prove this simulation push.

   RETURN:
   Fifth projected clause has ONE IH at ((caller,inv,saved,T)::stk), an actual
   target IntRet and bind, then caller active_inst. No source completed run.
   First invert normal phase and exceptional interval; dispatch must exclude
   RETFMP/DRET using source fmp_free/shape and supply control. The checked
   ld_nonopaque_ret_backward returns the SAME ret record (not merely related
   operand vectors); ordinary RET has ret.iret_adopt_fmp=NONE. These facts are
   mandatory before using the saved nine-field slice.
   lowerDloadOperationalClosure:270 ld_annotated_call_pop consumes source terminal
   annotation/IntRet, the SAVED decode/lookup/eval/setup and a source bind; it
   reconstructs run_blocks and resumed annotation. Thus the saved origin must
   align with setup; it is not a second induction hypothesis or an added premise.
   lowerDloadCallBoundaryTest:133 ld_return_pop_backward returns source IntRet and
   bind plus resumed account/frame/stack/floor bounds, but neither same ret nor
   complete resumed normal_data. It is not a RETURN constructor closure theorem.
   lowerDloadCallMemory:28 ld_call_return_memory uses CURRENT callee bytes and
   restricts E to surviving live owners; it does NOT restore saved caller memory.
   Current shared_state supplies accounts/transient/immutables/outcomes/returndata;
   saved nine-field slice supplies retained caller fields; saved envelope supplies
   restored caller AP/BP and params; saved owned-vars supplies labels and masked
   saved variable restoration after DRESTRICT output removal. Complete resumed
   normal_data and configured resumed caller position remain unmatched.
   Geometry: saved caller alloca_inv and bind_outputs/adopt_return_fmp allocation
   fields restore current validity; remaining saved states simply drop the head.
   See lowerDloadTargetValidity:31-34 for the actual allocation-field interfaces:
   ld_bind_outputs_allocas, bind_outputs_shared_fields, adopt_return_fmp_allocas.

   RESULT: CALL/RETURN are not proved. The historical proposed setup boundary
   above is now provided by ld_call_normal_setup_backward; successful empty-table
   entry is provided by ld_call_normal_entry_backward. ld_recursive_call_anchor
   below proves the geometry-preserving singleton INVOKE inversion, without an
   OK-step premise. Configured child positioning, saved push packaging and RETURN
   normal restoration remain residuals. These boundaries do not certify closure.
*)

(* Guard the shared saved slice without adding a parallel HOL predicate. *)
fun ld_refine_saved_when guard candidate =
  let
    val refined = ld_refine_saved candidate
    val (args,body) = strip_abs refined
    val (normal,exceptional) = dest_disj body
    val (ws,b) = strip_exists normal
    val (base,slice) = dest_conj b
  in list_mk_abs(args,mk_disj(list_mk_exists(ws,
       mk_conj(base,mk_imp(guard,slice))),exceptional)) end;
val ld_recursive_guarded_candidate =
  ld_refine_geometry (ld_refine_saved_when ``b:bool`` ld_recursive_candidate);

(* CALL observes an opcode, not a successful terminator step. *)
fun ld_call_zero candidate =
  let
    val (args,body) = strip_abs candidate
    val (g1,rest) = dest_conj body
    val (g2,alternatives) = dest_conj rest
    val (ws,b) = strip_exists (fst (dest_disj alternatives))
    fun named s = hd (filter (fn v => fst(dest_var v) = s) (ws @ args))
    val n = named "n" and code = named "code" and i = named "i"
    val a2 = named "a2" and a1 = named "a1"
    val j = named "j" and t = named "t" and ta = named "ta"
    val un = named "un" and ua = named "ua"
  in list_mk_abs(args,list_mk_conj [g1,g2,list_mk_exists(ws,
       list_mk_conj [b, ``^n = 0``, ``^code = [^i]``, ``^a2 = ^a1``,
         ``^j = ^i``, ``^t = ^ta``, ``^un = ^ua``])]) end;
val ld_recursive_call_zero = ld_call_zero ld_recursive_geometry_candidate;
val ld_recursive_guarded_call_zero = ld_call_zero ld_recursive_guarded_candidate;

Theorem ld_recursive_guarded_call_anchor[local]:
  (^ld_recursive_guarded_candidate) vs0 CT stk un gn j t /\
  j.inst_opcode = INVOKE ==>
  (^ld_recursive_guarded_call_zero) vs0 CT stk un gn j t
Proof
  reverse (BETA_TAC >> strip_tac >>
    (conj_tac >- first_assum ACCEPT_TAC) >>
    (conj_tac >- first_assum ACCEPT_TAC))
  >- (drule_all ld_revert_pair_interval_step >> simp[]) >>
  `MEM j code` by
    (qpat_x_assum `code <> []` mp_tac >>
     qpat_x_assum `j = _` mp_tac >>
     TRY (qpat_x_assum `n < LENGTH code` mp_tac) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `code` >> simp[] >>
     Cases_on `n` >> simp[] >> metis_tac[MEM_EL]) >>
  `j = i` by
    (irule o1ContractLowerDloadTheory.lower_dload_inst_supply_control >>
     simp[] >> metis_tac[]) >>
  `code = [i] /\ a2 = a1` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     `i.inst_opcode = INVOKE` by metis_tac[] >>
     simp[lower_dload_inst_supply_def]) >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n < LENGTH code` mp_tac >>
       qpat_x_assum `code = [i]` SUBST_ALL_TAC >> simp[] >> NO_TAC) >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `AG`, `tn`, `fn`, `i`,
    `s`, `ta`, `ua`, `V`, `U`, `E`, `H`, `BP`, `BH`, `live`, `keys`, `A`,
    `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`, `a2`, `a3`,
    `pre`, `post`, `p`, `code`, `tail`, `bpre`, `bpost`, `qpre`, `qpost`,
    `supports`, `savedkeys`, `s0`, `n`] >>
  asm_rewrite_tac [] >> simp[] >>
  qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
  asm_rewrite_tac []
QED

Theorem ld_recursive_call_anchor:
  (^ld_recursive_geometry_candidate) vs0 CT stk un gn j t /\
  j.inst_opcode = INVOKE ==>
  (^ld_recursive_call_zero) vs0 CT stk un gn j t
Proof
  mp_tac (Q.INST [`b` |-> `F`] ld_recursive_guarded_call_anchor) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >>
  disch_then ACCEPT_TAC
QED

fun ld_recursive_guarded_call_goal result =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
    val clause = subst [p |-> ld_recursive_guarded_candidate]
      (List.nth(strip_conj clauses,3))
    val (v0::ct::rest,b) = strip_forall clause
    val (premise,post) = dest_imp b
    val (_,post_args) = strip_comb post
    val conclusion = list_mk_comb(result,post_args)
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,mk_imp(premise,conclusion))) end;

fun ld_guarded_call_header_for result = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^(ld_recursive_guarded_call_goal result)``;

val ld_guarded_call_header = ld_guarded_call_header_for ld_recursive_guarded_candidate;
val ld_stopped_call_result =
  ld_map_combined_normal ``need_history ==> ^ld_stopped_source`` ld_recursive_guarded_candidate;
val ld_stopped_call_header = ld_guarded_call_header_for ld_stopped_call_result;

Theorem ld_recursive_guarded_call_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_stopped_call_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> rpt gen_tac >> strip_tac >>
  drule_all ld_recursive_guarded_call_anchor >>
  qpat_x_assum `(^ld_recursive_guarded_candidate) _ _ _ _ _ _ _` kall_tac >>
  CONV_TAC (LAND_CONV (DEPTH_CONV BETA_CONV)) >> strip_tac >>
  qpat_x_assum `!q. q < LENGTH astk ==> _` (mk_asm "saved_tail") >>
  CONV_TAC (REWR_CONV (GSYM (Q.SPEC `ARB` markerTheory.label_def))) >>
  gvs[] >>
  `lookup_function nm CT.ctx_functions = SOME callee` by
    (qpat_assum `CT.ctx_functions = _` SUBST1_TAC >>
     pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >> first_assum ACCEPT_TAC) >>
  drule_all lower_dload_stage_lookup_indexed >> strip_tac >>
  rename1 `lookup_function nm CS.ctx_functions = SOME child` >>
  rename1 `fn_pass_step rpolicy (CFP_Simple VP_LowerDload) obs supply child output` >>
  `?raw. lower_dload_function_supply supply child = (callee,raw)` by
    (qpat_assum `output.fpo_function = callee` mp_tac >>
     qpat_assum `fn_pass_step _ _ obs _ _ _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.fn_pass_step_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >> metis_tac[]) >>
  `MEM i (fn_insts fn)` by
    (qpat_assum `active_inst fn i s''` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `opaque_use_ok fn` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = cpre ++ [fn] ++ cpost` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
  `?floor. ptr_discipline floor CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_src_inv_def] >> metis_tac[]) >>
  `~(pure_decode_opcode i.inst_opcode \/
     MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `taint_ok fn tn' i s''` by
    (drule_all lowerDloadReachableDisciplineTheory.ld_annotated_taint_ok_nonwindow >> simp[]) >>
  drule_at (Pat `ld_normal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
    lowerDloadCallNormalEntryTheory.ld_call_normal_entry_backward >>
  simp[] >>
  disch_then (qspec_then `out.fpo_function` assume_tac) >>
  first_x_assum (drule_at (Pat `lower_dload_function_supply _ _ = _`)) >>
  disch_then (drule_at (Pat `taint_ok _ _ _ _`)) >>
  simp[] >>
  disch_then (qspecl_then [`s1`,
    `set (MAP (\a. a.inst_id) (FILTER (\a. a.inst_opcode = ALLOCA) (fn_insts callee))) DIFF
     set (MAP (\a. a.inst_id) (fn_insts child))`] mp_tac) >>
  simp[] >> strip_tac >>
  `first_block_no_phi child /\
   ALL_DISTINCT (MAP (\bb. bb.bb_label) child.fn_blocks)` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `lookup_function nm CS.ctx_functions = SOME child` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       lookup_function_def, FIND_thm] >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_fn_shape_def, venomWfTheory.wf_function_def,
       fn_labels_def] >> metis_tac[venomExecPropsTheory.FIND_MEM]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) callee.fn_blocks)` by
    (qpat_assum `lower_dload_function_supply supply child = _`
       (mp_then Any mp_tac o1ContractLowerDloadTheory.lower_dload_function_supply_labels) >>
     simp[fn_labels_def]) >>
  drule_all lowerDloadCallEntryPositionTheory.ld_call_entry_position >> strip_tac >>
  CONV_TAC (REWR_CONV markerTheory.label_def) >> BETA_TAC >>
  conj_asm1_tac >-
    (qpat_assum `s1 = cs` SUBST1_TAC >>
     irule venomMemPropsTheory.alloca_inv_empty >>
     qpat_assum `setup_callee callee args s = SOME cs` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[setup_callee_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  conj_tac >- (rpt strip_tac >> gvs[] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `ld_normal_data CS child _ _ _ _ _ _ _ _ _ _ _ _ _ _ (sf::astk) _ _ _ _ _ (tf::gstk) _` >>
  `ld_annotated_reachable vs0 CS (sf::astk) k FEMPTY
    (MAP (ld_op_prov AG) ops) FEMPTY (tn' with t_var := FEMPTY) child i' ss1` by
    (simp[Abbr `sf`] >> irule ld_annotated_reachable_call >>
     goal_assum (drule_at Any) >> simp[] >>
     conj_tac >-
       (qpat_x_assum `CS.ctx_functions = pre' ++ child::post'` (SUBST1_TAC o SYM) >>
        first_assum ACCEPT_TAC) >>
     qpat_x_assum `ss1 = ss` SUBST_ALL_TAC >> conj_tac >> first_assum ACCEPT_TAC) >>
  `frame_reach CS fn s0 i s''` by
    (drule_all lowerDloadOperationalClosureTheory.ld_annotated_prefix_at_origin >> simp[]) >>
  `ld_stack_origin vs0 CS (MAP ld_erase_frame (sf::astk)) child ss` by
    (simp[lowerDloadReachabilityTheory.ld_stack_origin_cons, ld_erase_frame_def, Abbr `sf`] >>
     goal_assum (drule_at Any) >> simp[] >> metis_tac[]) >>
  qabbrev_tac `V = set (fn_ir_vars fn)` >>
  qabbrev_tac `keys = set (MAP (\a. a.inst_id)
    (FILTER (\a. a.inst_opcode = ALLOCA) (fn_insts out.fpo_function))) DIFF
    set (MAP (\a. a.inst_id) (fn_insts fn))` >>
  `(^ld_recursive_saved_push) E 0` by
    (BETA_TAC >> simp[Abbr `V`, Abbr `keys`, Abbr `sf`, Abbr `tf`] >>
     conj_tac >-
       (qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
        simp[lowerDloadNormalDataTheory.ld_normal_data_def,
          lowerDloadCoverageInvariantTheory.ld_frame_data_def,
          lowerDloadFrameCertificateTheory.ld_saved_embedded_def,
          lowerDloadPairedBoundaryTheory.ld_owned_vars_def, op_taint_def] >>
        rpt strip_tac >> asm_rewrite_tac[]) >>
     conj_tac >-
       (qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (mp_then Any mp_tac lowerDloadNormalDataTheory.ld_normal_data_frame) >>
        disch_then (mp_then Any mp_tac lowerDloadCoverageInvariantTheory.ld_frame_data_definedness) >> simp[]) >>
     conj_tac >-
       (qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (mp_then Any mp_tac lowerDloadNormalDataTheory.ld_normal_data_masks) >>
        simp[op_taint_def]) >>
     conj_tac >-
       (qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
          (mp_then Any mp_tac lowerDloadNormalDataTheory.ld_normal_data_masks) >>
        simp[op_taint_def]) >>
     qexistsl_tac [`k`,`tn'`,`s0`,`fa`,`fb`,`cpre`,`cpost`,`gpre`,`gpost`,
       `observed`,`out`,`bpre`,`bpost`,`qpre`,`qpost`,`a0`,`a3`,
       `pre`,`post`,`p`,`tail`,`a1`,`a1`] >>
     simp[] >>
     conj_tac >-
       (qpat_assum `CS.ctx_functions = cpre ++ [fn] ++ cpost` mp_tac >>
        qpat_assum `CS.ctx_functions = pre' ++ child::post'` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
     conj_tac >-
       (qpat_assum `CT.ctx_functions = gpre ++ [out.fpo_function] ++ gpost` mp_tac >>
        qpat_assum `CT.ctx_functions = before ++ callee::after` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
     qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_then Any strip_assume_tac lowerDloadNormalDataTheory.ld_normal_data_frame) >>
     drule lowerDloadCoverageInvariantTheory.ld_frame_data_shared >>
     disch_then (mp_then Any strip_assume_tac lowerDloadSharedStateTheory.ld_shared_state_environment) >>
     simp[] >>
     qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_then Any ACCEPT_TAC lowerDloadNormalDataTheory.ld_normal_data_envelope)) >>
  `!q. q < LENGTH (sf::astk) ==> (^ld_recursive_saved_push) E q` by
    (BETA_TAC >>
     CONV_TAC (BINDER_CONV (LAND_CONV (REWRITE_CONV [LENGTH]))) >>
     qpat_assum `LENGTH astk = LENGTH gstk` (fn th =>
       CONV_TAC (BINDER_CONV (LAND_CONV (REWRITE_CONV [th])))) >>
     match_mp_tac (CONV_RULE (RAND_CONV (BINDER_CONV (LAND_CONV (REWRITE_CONV [LENGTH]))))
       (BETA_RULE ld_recursive_saved_cons)) >> conj_tac >-
       (asm "saved_tail" mp_tac >>
        qpat_assum `LENGTH astk = LENGTH gstk` (fn th => pure_rewrite_tac [th]) >>
        pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >>
        disch_then ACCEPT_TAC) >>
       first_assum (ACCEPT_TAC o BETA_RULE)) >>
  Cases_on `in_revert_forward child ss1`
  >- suspend "exceptional_child_entry" >>
  disj1_tac >>
  qexistsl_tac [`sf::astk`, `tf::gstk`, `k`, `FEMPTY`,
    `MAP (ld_op_prov AG) ops`, `FEMPTY`, `tn' with t_var := FEMPTY`,
    `child`, `i'`, `ss1`, `s1`, `tn with t_var := FEMPTY`,
    `set (fn_ir_vars child)`,
    `{v | v IN set (fn_ir_vars child) /\ ~retpc_var child v}`,
    `E`, `FEMPTY`, `MAP (ld_op_prov BH) ops`, `FEMPTY`, `live`,
    `set (MAP (\a. a.inst_id) (FILTER (\a. a.inst_opcode = ALLOCA) (fn_insts callee))) DIFF
     set (MAP (\a. a.inst_id) (fn_insts child))`, `{}`, `A::suspended`,
    `s.vs_alloca_next`, `supply`, `raw`, `bb'`, `gb'`, `supply`, `supply`,
    `amid`, `aend`, `[]`, `post''`, `[]`, `code`, `tail'`, `[]`, `bpost'`,
    `[]`, `qpost'`, `V::supports`, `keys::savedkeys`, `ss`, `0`] >>
  reverse conj_tac >-
    (disch_tac >>
     `ptr_discipline vs0.vs_alloca_next CS vs0` by
       (drule_all lowerDloadReachableFloorTheory.ld_o1_src_inv_frontier_discipline_static >>
        disch_then ACCEPT_TAC) >>
     drule_all ld_source_history_after_entry >> disch_then ACCEPT_TAC) >>
  reverse conj_tac >- (first_assum ACCEPT_TAC) >>
  reverse conj_tac >-
    (disch_tac >>
     qpat_assum `ld_normal_data CS fn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
       (mp_then (Pat `ld_normal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
         mp_tac (BETA_RULE lowerDloadSavedGeometryTheory.ld_saved_geometry_call_push)) >>
     disch_then (qspecl_then [`savedkeys`, `tf`, `sf`] assume_tac) >>
     gen_tac >> disch_tac >> first_x_assum irule >>
     simp[Abbr `sf`, Abbr `tf`, Abbr `keys`] >>
     first_x_assum irule >> first_assum ACCEPT_TAC) >>
  qpat_assum `!q. q < LENGTH (sf::astk) ==> _` (fn th => pure_rewrite_tac [BETA_RULE th]) >>
  asm_rewrite_tac [] >>
  conj_tac >-
    (qpat_assum `ld_normal_data CS child _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _` mp_tac >>
     qpat_assum `ss1 = ss` SUBST1_TAC >> qpat_assum `s1 = cs` SUBST1_TAC >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  conj_tac >-
    (qexistsl_tac [`pre'`, `post'`, `before`, `after`, `obs`, `output`] >>
     asm_rewrite_tac []) >>
  simp[lower_dload_blocks_supply_def, lower_dload_insts_supply_def,
    Abbr `sf`, Abbr `tf`]
QED

Resume ld_recursive_guarded_call_clause_static[exceptional_child_entry]:
  `MEM child obs.cu_context.ctx_functions /\ ir_supply_covers_unit supply obs` by
    (qpat_assum `fn_pass_step _ _ obs supply child output` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.fn_pass_step_def,
       venomFnScheduleRunnerTheory.lookup_unique_function_def, AllCaseEqs()] >>
     rpt strip_tac >> gvs[] >>
     `MEM child (FILTER (\f. f.fn_name = child.fn_name)
        obs.cu_context.ctx_functions)` by simp[] >> gvs[MEM_FILTER]) >>
  `EVERY (\v. MEM v supply.irs_used_vars)
    (FLAT (MAP inst_ir_vars bb'.bb_instructions))` by
    (qpat_assum `MEM child obs.cu_context.ctx_functions` mp_tac >>
     qpat_assum `ir_supply_covers_unit supply obs` mp_tac >>
     qpat_assum `child.fn_blocks = bb'::bpost'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[venomFnScheduleRunnerTheory.ir_supply_covers_unit_def,
       venomFnScheduleRunnerTheory.list_subset_def, irSupplyTheory.unit_ir_vars_def,
       irSupplyTheory.fn_ir_vars_def, irSupplyTheory.block_ir_vars_def,
       EVERY_MEM, MEM_FLAT, MEM_MAP] >>
     fs[lambdify irSupplyTheory.block_ir_vars_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[MEM]) >>
  `lower_dload_insts_supply supply (TAKE ss1.vs_inst_idx bb'.bb_instructions) = ([],supply)` by
    simp[lower_dload_insts_supply_def] >>
  `get_instruction gb' s1.vs_inst_idx = SOME inst` by
    (qpat_assum `gb'.bb_instructions = code ++ tail'` mp_tac >>
     qpat_assum `inst = HD code` mp_tac >>
     qpat_assum `code <> []` mp_tac >>
     qpat_assum `s1.vs_inst_idx = 0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `code` >>
     simp[venomInstTheory.get_instruction_def]) >>
  `s1.vs_inst_idx = LENGTH ([]:instruction list)` by simp[] >>
  drule_all ld_configured_revert_interval_entry >> strip_tac >>
  disj2_tac >> qexistsl_tac [`gb'`, `copypos`, `endpos`] >> asm_rewrite_tac []
QED

Finalise ld_recursive_guarded_call_clause_static[local]

Theorem ld_recursive_guarded_call_clause[local]:
  ^ld_guarded_call_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (SIMP_RULE pure_ss [IMP_CLAUSES, AND_CLAUSES] (BETA_RULE
    (Q.INST [`need_history` |-> `F`] ld_recursive_guarded_call_clause_static))) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED
val _ = save_thm ("ld_recursive_guarded_call_clause",
                  ld_recursive_guarded_call_clause);

val ld_geometry_call_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_geometry_call_goal``;

Theorem ld_recursive_geometry_call_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_geometry_call_header)
Proof
  mp_tac (Q.INST [`b` |-> `F`, `need_history` |-> `F`] ld_recursive_guarded_call_clause_static) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  pure_rewrite_tac [IMP_CLAUSES, AND_CLAUSES] >> disch_then ACCEPT_TAC
QED

Theorem ld_recursive_geometry_call_clause:
  ^ld_geometry_call_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_geometry_call_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

(* RETURN restoration diagnostic (not an asserted theorem).
   This interface universally fixes the EXISTING normal witnesses. The only
   additional operational premises are the nonempty projected RETURN stack,
   IntRet, and target binding. No saved normal_data or completed run is added.
   The result uses the SAME s and ret for source binding, and retains current
   global masks. The existential floor is intentionally an obligation. *)
val ld_proposed_return_normal_restore =
  let
    val (args,body) = strip_abs ld_recursive_geometry_candidate
    val (g1,rest) = dest_conj body
    val (g2,alts) = dest_conj rest
    val (ws,b) = strip_exists (fst (dest_disj alts))
    val extra = ``astk <> [] /\ gstk <> [] /\
      step_inst fuelT CT j t = IntRet ret tend /\
      bind_outputs (HD gstk).lf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state (HD gstk).lf_state tend)) = SOME tr``
    val result = ``?sr floor.
      step_inst fuelS CS i s = IntRet ret s /\ ret.iret_adopt_fmp = NONE /\
      bind_outputs (HD astk).lf_inst.inst_outputs ret.iret_values
        (merge_callee_state (HD astk).lf_state s) = SOME sr /\
      (let sf = HD astk; tf = HD gstk;
           keep = COMPL (set (HD astk).lf_inst.inst_outputs);
           tvkeep = COMPL (set (HD gstk).lf_inst.inst_outputs) in
       let owners = {owner | ?bs sz. ld_live (TL astk) sf.lf_local sf.lf_params
                         (DRESTRICT sf.lf_prov keep) (owner,(bs,sz))} in
       owners SUBSET live /\
       ld_normal_data CS sf.lf_fn (HD supports)
         {v | v IN HD supports /\ ~retpc_var sf.lf_fn v}
         lo (DRESTRICT E owners) sf.lf_local tf.lf_local sf.lf_params tf.lf_params
         (DRESTRICT sf.lf_prov keep) (DRESTRICT tf.lf_prov tvkeep)
         (tn with t_var := DRESTRICT sf.lf_tvar keep)
         (un with t_var := DRESTRICT tf.lf_tvar tvkeep) sr tr
         (TL astk) owners (HD savedkeys) (32 * SUM (MAP CARD (TL suspended)))
         (HD suspended) (TL suspended) (TL gstk) floor)``
    (* Rebind free interface names to the actual candidate witnesses. *)
    fun align tm = subst (List.mapPartial (fn v =>
      case List.find (fn w => fst(dest_var w) = fst(dest_var v) andalso
                             type_of w = type_of v) (ws @ args) of
        NONE => NONE | SOME w => SOME (v |-> w)) (free_vars tm)) tm
    val env = ``ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
      dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
      o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
      lo = vs0.vs_alloca_next``
  in list_mk_forall(args @ ws,
       mk_imp(list_mk_conj [align env,g1,g2,b,align extra],align result)) end;

(* Exhaustive premise/conclusion provenance ledger for the quotation above.

   INPUTS: env is exactly the common generated-clause environment used by CALL.
   g1/g2/b are extracted from the existing geometry candidate, NOT a second
   certificate. Nonempty astk/gstk follows from the RETURN projection cons and
   equal lengths. IntRet and target bind are precisely projected rule 5; the
   projection identifies saved function/instruction/state/tvar with HD gstk.
   No current source success, caller IH, saved memory or restoration result is
   an input. fuelS is arbitrary for non-INVOKE RET, just as in OpaqueExecution.

   ANCHOR: exceptional copy/ASSIGN/REVERT interval has no IntRet, by RevertSuffix.
   Expanded DLOAD/DLOADBYTES instructions have no IntRet (supply classification
   plus opcode semantics), hence n=0 and singleton original instruction. Under
   source fn_ptr_ok, RETFMP/DRET are excluded; only RET can produce IntRet.
   This requires a RETURN analogue of call_anchor; it is NOT proved here.
   ReachableDiscipline supplies fn_ptr_ok, taint_ok and provenance-domain bounds;
   shape supplies opaque_use_ok; fn_ir_vars supplies operand support.
   ld_nonopaque_ret_resumed_owned_backward fixes the SAME ret and sr and gives
   resumed owned-vars at E. Its entry_taint wrappers are ONLY the t_var relation,
   not the proposed full taint state. RET implies tend=t and adopt_fmp=NONE.

   SOURCE POP: saved annotation/origin alone does not state child setup.
   Invert CURRENT annotated reachability with nonempty stack (or its erased
   frame_reachable prefix) and current stack_origin_cons: this yields decode,
   source callee lookup, eval operands and setup at the actual saved head.
   ld_stack_origin_setup_eq aligns that setup with the prefix origin.
   ld_annotated_call_pop then reconstructs the source completed run and resumed
   annotation from sr; it does not assume a second recursive IH. Saved head
   origin is the resumed caller origin. Configured successor uses saved pre/p
   supply split and actual target caller active_inst, as in ordinary_next.

   SURVIVORS: owners is ALL resumed ld_live roots, not just active locals.
   Every restricted head selection is an old head selection (restrict_selected).
   Every tail selection is an old stack selection. Hence owners SUBSET live by
   current normal_data live inclusion. All tail locals, parameters and variable
   provenance are retained, even when absent from the active caller locals.
   ld_saved_embedded_restrict/ld_saved_stack_restrict apply to each tail with
   the SAME support/key/charge witnesses. SavedExtension's selected transport
   handles indexed certificates and their additional parameter value envelope:
   E lookup is unchanged on each selected sf.lf_params owner. An unselected
   NONE parameter needs no entry. Do NOT replace this with table-wide equality.
   TableSupport return_pruned_snapshot/entries preserve a supplied snapshot;
   they do not manufacture one and are not needed for plain E restriction.

   NORMAL_DATA INVENTORY (line numbers refer to NormalData definition):
   11 frame_data: saved embedding restores layout, params and restricted prov;
      same-ret producer restores non-retpc owned vars. Saved full-support
      definedness plus bind_outputs restores definedness, including retpc.
      Shared-state uses saved nine-field slice (call/tx/block contexts, hashes,
      code/data, fmp/call-entry-fmp/initial-fmp); current callee supplies accounts,
      transient/immutables/outcomes/returndata. E restriction needs the selected
      support argument above, also for head local/params/restricted variables.
   12 provenance owners: selected active roots are in owners by definition.
   13-18 lower/no-wrap/separation: inherit current geometry on owners SUBSET live
      and site_entry_restrict. No pointer-address equality is substituted.
   19-20 bytes: ld_call_return_memory, using CURRENT callee tn.t_mem/un.t_mem;
      bind and merge retain callee memory. No absence-of-writes premise needed.
   21-22 account: saved_embedded_return_account and bind allocation fields;
      head charge is 32*SUM(CARD(TL suspended)), A is HD suspended. NormalData
      has no retained current-callee A after pop. TargetGeometry return supplies
      restored frontier equation, frame_bound and tail stack_bound (line 23).
   24 floor: NOT supplied by saved_embedded or saved nine-field slice. Existing
      ld_return_floor needs allocas_from floor saved_target and its lower bound.
      Candidate saves neither a floor nor the saved representation disjunction.
   25 live lower bound: current live inclusion plus survivors; source annotation
      coherence identifies source bs for the same owner when using E entries.
   27-28 endpoints: source resumed annotated bounds and target paired_live_endpoints
      plus return geometry; CURRENT callee frontier bound is insufficient here.
   29-30 representation: ld_representation_return requires representation in the
      SAVED target caller at an appropriate saved floor. Current representation
      refers to CURRENT callee allocas and floor, which cannot simply be restored.
      This is the main UNDISCHARGED semantic interface. A saved snapshot carrying
      floor/representation, stable on selected E entries, would suffice; whether
      it follows from the candidate without refinement is not established.
   31-32 var masks: saved head pointwise count-32 bounds; DRESTRICT clears outputs.
   33-34 global masks: current callee masks unchanged, not saved stn masks.
   35-41 envelope: saved head disjunction, bind/merge restore caller params;
      use selected parameter support to transport its ld_owned_value through E'.
   42 gas: current callee readings, retained by merge/bind on both sides.
   43-45 off-address accounts/transient: current callee facts and restored saved
      call address; internal setup preserves cc_address. Need explicit source
      setup-origin field transport, not equality of unrelated saved/callee ctxs.

   MISSING CHECKPOINTS, not unexplained new assumptions:
   (a) RETURN ordinary-anchor inversion and annotated-stack setup elimination;
   (b) complete saved-slice/current-shared-state merge and support-restriction
       packaging (existing elementary boundaries suffice in principle);
   (c) saved floor/representation recovery or candidate refinement. No theorem
       currently found derives the premises of representation_return from this
       exact candidate. Choose/refine that interface BEFORE an omnibus proof.
   Suggested compact addition if refinement is required: save one existential
   caller floor together with allocas_from, floor/frontier bounds and selected
   representation at INVOKE; use support transport under allocation extension
   and owner restriction. Do not save old bytes or global taints. This diagnostic
   does not authorize that change and proves no exact RETURN closure. *)

(* Shared-witness saved geometry refinement. Old candidates and theorem
   statements above are deliberately unchanged. *)
val ld_recursive_saved_candidate = ld_refine_saved ld_recursive_candidate;

Theorem ld_recursive_saved_forget:
  !vs0 CT stk un gn j t.
    (^ld_recursive_saved_candidate) vs0 CT stk un gn j t ==>
    (^ld_recursive_candidate) vs0 CT stk un gn j t
Proof
  rpt gen_tac >> BETA_TAC >>
  disch_then (DISJ_CASES_THEN2 mp_tac mp_tac)
  >- (rpt (disch_then (CHOOSE_THEN mp_tac)) >>
      disch_then (assume_tac o CONJUNCT1) >> disj1_tac >>
      qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `AG`, `tn`, `fn`, `i`,
        `s`, `ta`, `ua`, `V`, `U`, `E`, `H`, `BP`, `BH`, `live`, `keys`, `A`,
        `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`, `a2`, `a3`,
        `pre`, `post`, `p`, `code`, `tail`, `bpre`, `bpost`, `qpre`, `qpost`,
        `supports`, `savedkeys`, `s0`, `n`] >> first_assum ACCEPT_TAC) >>
  disch_then assume_tac >> disj2_tac >> first_assum ACCEPT_TAC
QED

val ld_recursive_saved_clause_goals =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
    val originals = strip_conj clauses
    val _ = if length originals = 5 then ()
            else raise Fail "expected five projected constructor clauses"
  in map (subst [p |-> ld_recursive_saved_candidate]) originals end;
val [ld_recursive_saved_entry_goal,ld_recursive_saved_next_goal,
     ld_recursive_saved_block_goal,ld_recursive_saved_call_goal,
     ld_recursive_saved_return_goal] = ld_recursive_saved_clause_goals;

(* Saved-geometry integration audit (supersedes only the geometric gap in the
   earlier RETURN ledger, not its other restoration obligations).

   The five terms ld_recursive_saved_{entry,next,block,call,return}_goal above
   are the actual projected rules with ONE shared-witness candidate substituted.
   They are prospective obligations, NOT five proved clauses. In the following
   S abbreviates ld_indexed_saved_geometry lo E astk gstk savedkeys.

   ENTRY: ld_recursive_entry_clause chooses astk=gstk=savedkeys=[]. Therefore
   ld_saved_geometry_empty closes S for precisely those witnesses. The closed
   old entry theorem hides them; it is not itself a strengthened producer.
   Reuse the entry data/control assembly before its existential packaging.

   NEXT strict prefix: ld_recursive_anchor_prefix_next keeps E,astk,gstk,
   savedkeys and OLD ta,ua,s literally (only n,t,un change). S is identical.
   Its arbitrary P is a predicate of ta only, not a predicate of all witnesses:
   setting P cannot in general add S inside the hidden existential. A separately
   named strong prefix consumer must retain S during that same packaging.

   NEXT ordinary completion: ld_recursive_ordinary_next_anchor chooses the same
   E,astk,gstk,savedkeys at source successor; only current AG/BH/tn and position
   change. Its data producer ld_normal_ordinary_backward and configured source
   position reasoning remain reusable. S is identical; no transport needed.
   BLOCK: ld_recursive_block_anchor supplies singleton/phase-zero inversion;
   ld_recursive_block_clause_anchor_static obtains source jump/entry data and packages
   exactly the old E,astk,gstk,savedkeys. S is again identical (current phi
   provenance does not occur in it). Use data/control before old packaging.

   NEXT ALLOCA completion: ld_configured_alloca_next_backward explicitly returns
   E',L',H',k' and source annotation. E' is E in the cached case and an update at
   (0,k) in the fresh case (CoverageAlloca), NOT an arbitrary hidden successor
   table. ld_recursive_alloca_next_anchor[saved_successor] already proves lookup
   agreement on ALL old ld_live astk L AP AG roots via ld_annotated_serial.
   ld_saved_geometry_root_inclusion maps every indexed selection to these roots;
   ld_indexed_saved_geometry_transport then supplies S at precisely E'. The
   serial-delete step does not change the old indexed root selections. Do not
   try to strengthen the existential ld_recursive_alloca_next conclusion.

   NEXT DLOADBYTES: ld_configured_bytes_next_backward (CoverageBytes) returns
   data with E,astk,gstk unchanged; ld_recursive_bytes_next_anchor_static packages those
   same witnesses and savedkeys. NEXT DLOAD: ld_configured_load_next_backward
   (CoverageLoad) and ld_recursive_geometry_load_next likewise keep these four
   witnesses; scratch execution only changes A/current provenance/taint.
   Thus both use literal S, not E transport or a scratch-inclusive target stack.

   Exceptional paths: ld_recursive_exceptional_next_anchor and
   ld_recursive_configured_revert_anchor construct the exceptional disjunct,
   which is literally unchanged in the saved candidate. No S is needed there.
   This includes normal-completion and block/call entry into revert-forward.
   Strict-prefix normal data must not be continued past that entry.

   CALL: ld_recursive_call_anchor proves singleton INVOKE inversion for the
   GEOMETRY candidate. ld_call_normal_entry_backward supplies source setup and
   entered child normal_data. Inside ld_recursive_geometry_call_clause, the
   actual saved records sf/tf retain parent L/AP/AG and parent t; its normal
   packaging chooses sf::astk,tf::gstk,E,keys::savedkeys. Hence
   ld_saved_geometry_call_push supplies S with exactly those witnesses, using
   PARENT normal_data, not child normal_data. Child live/current tables and A={}
   do not alter S. Closed old CALL theorem hides sf/tf; reuse its setup and
   configured-entry outputs before packaging, not by strengthening its result.

   RETURN: generated rule 5 has only the current IH and target IntRet/bind.
   The saved source origin/setup elimination and same-ret reconstruction from
   the earlier RETURN ledger are still required; no caller IH is introduced.
   After identifying heads a,g, ld_saved_geometry_head_consume uses current
   merge/bind/adopt and the provenance output restriction for the resumed head.
   It supplies saved floor, allocas_from, floor/frontier bound and selected
   representation, discharging old ledger items 24 and 29-30 ONLY.
   Choose owners={owner | ?bs sz. ld_live astk L AP AG (owner,(bs,sz))}, where
   AG is resumed restricted provenance and L/AP are restored caller tables.
   ld_saved_geometry_return_tail then retains S at DRESTRICT E owners for
   astk,gstk,savedkeys after pop. The resumed-owner premise is by construction;
   every deeper tail frame is covered by root_inclusion. Current callee memory
   and global masks still come from ld_call_return_memory and current data.
   Other frame_data/shared-state/envelope/off-address restoration and configured
   successor obligations in the earlier RETURN ledger remain genuinely open.

   COHERENCE DECISION FOR REVIEW (not a candidate mutation): saved_candidate
   refines BASE ld_recursive_candidate, whereas the checked DLOAD and CALL
   consumers use ld_recursive_geometry_candidate. The saved candidate alone
   does NOT entail alloca_inv t, saved-state validity, or alloca_inv ta. Before
   constructor closure, choose ONE combined quotation: apply the existing
   ld_refine_geometry to ld_recursive_saved_candidate, preserving S inside its
   normal witnesses, and generate its five projected clauses. Needed bridges
   are separately named combined ENTRY/prefix/ordinary/alloca/bytes/load/BLOCK/
   CALL/exceptional consumers retaining S in the existing witness assembly,
   plus RETURN restoration. Preserve every existing theorem statement. There
   is no justification for old-existential-successor => strengthened-successor.
   The old pending RETURN geometry-recovery route is superseded by the saved
   head slice; the other pending RETURN producer obligations remain relevant.
   This audit does not certify any full constructor closure or final taint row.
*)

val _ = if length ld_recursive_saved_clause_goals = 5 andalso
  List.all (fn t => type_of t = bool) ld_recursive_saved_clause_goals
  then () else raise Fail "saved projected clause audit: expected five booleans";


(* Sole combined prospective closure candidate: geometry and saved slices
   share the normal arm's witnesses. Clause terms below are not proofs. *)
val ld_recursive_decode_tail = ``\gn j t.
  ?bb. lookup_block t.vs_current_bb gn.fn_blocks = SOME bb /\
    get_instruction bb t.vs_inst_idx = SOME j /\ decode_abort_prefix_at bb t``;

val ld_recursive_combined_base = ld_refine_geometry ld_recursive_saved_candidate;

val ld_recursive_combined_candidate =
  let
    val (args,body) = strip_abs ld_recursive_combined_base
    val [current,saved,alternatives] = strip_conj body
    val (normal,exceptional) = dest_disj alternatives
    val tail = list_mk_comb(ld_recursive_decode_tail,List.drop(args,4))
  in list_mk_abs(args,list_mk_conj [current,saved,
       list_mk_disj [ld_retain_stopped_normal args normal, exceptional, rhs (concl (DEPTH_CONV BETA_CONV tail))]]) end;

Theorem ld_recursive_decode_tail_window:
  (^ld_recursive_decode_tail) gn j t ==>
  (MEM j.inst_opcode [MLOAD; ILOAD; SHA3] \/
    pure_decode_opcode j.inst_opcode \/ j.inst_opcode = ASSERT \/
    (j.inst_opcode = NOP /\ j.inst_operands = [] /\ j.inst_outputs = [])) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE
Proof
  BETA_TAC >> strip_tac >> drule_all decodeStopReachTheory.decode_abort_window >>
  disch_then (assume_tac o CONJUNCT1) >>
  gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
      decodeAbortDefsTheory.operand_only_opcode_def, is_terminator_def]
QED

Theorem ld_recursive_decode_tail_next[local]:
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  (^ld_recursive_decode_tail) gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_decode_tail) gn j' (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> strip_tac >>
  drule_all decodeStopReachTheory.decode_abort_prefix_step >> strip_tac >>
  qpat_x_assum `!fuel ctx t'. step_inst _ _ _ _ = OK _ ==> _` drule_all >>
  strip_tac >> qexists_tac `bb` >> simp[] >>
  qpat_assum `active_inst gn j' _` mp_tac >>
  simp[NoAsms, active_inst_def] >> strip_tac >>
  `lookup_block t.vs_current_bb gn.fn_blocks = SOME bb'` by
    (irule MEM_lookup_block >> asm_rewrite_tac []) >>
  gvs[get_instruction_def]
QED

Theorem ld_recursive_combined_base_forget[local]:
  !vs0 CT stk un gn j t.
    (^ld_recursive_combined_candidate) vs0 CT stk un gn j t /\
    ~(^ld_recursive_decode_tail) gn j t ==>
    (^ld_recursive_combined_base) vs0 CT stk un gn j t
Proof
  rpt gen_tac >> BETA_TAC >>
  disch_then (CONJUNCTS_THEN2 (REPEAT_TCL CONJUNCTS_THEN assume_tac) assume_tac) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(?astk gstk. _) \/ _` (DISJ_CASES_THEN2 mp_tac mp_tac)
  >- (disch_tac >> disj1_tac >> pop_assum mp_tac >> rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj2_tac >> ACCEPT_TAC th)
    (fn yes => qpat_x_assum `~(?bb. _)`
      (fn no => CONTR_TAC (MP (NOT_ELIM no) yes))))
QED

Theorem ld_recursive_combined_saved_forget:
  !vs0 CT stk un gn j t.
    (^ld_recursive_combined_candidate) vs0 CT stk un gn j t /\
    ~(^ld_recursive_decode_tail) gn j t ==>
    (^ld_recursive_saved_candidate) vs0 CT stk un gn j t
Proof
  rpt gen_tac >> disch_then (mp_tac o MATCH_MP ld_recursive_combined_base_forget) >>
  BETA_TAC >> disch_then (mp_tac o CONJUNCT2 o CONJUNCT2) >>
  disch_then (DISJ_CASES_THEN2 mp_tac (fn th => disj2_tac >> ACCEPT_TAC th)) >>
  disch_tac >> disj1_tac >> pop_assum mp_tac >> rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (ACCEPT_TAC o CONJUNCT1)
QED

val ld_recursive_combined_clause_goals =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
    val originals = strip_conj clauses
    val _ = if length originals = 5 then ()
            else raise Fail "expected five projected constructor clauses"
  in map (subst [p |-> ld_recursive_combined_candidate]) originals end;
val [ld_recursive_combined_entry_goal,ld_recursive_combined_next_goal,
     ld_recursive_combined_block_goal,ld_recursive_combined_call_goal,
     ld_recursive_combined_return_goal] = ld_recursive_combined_clause_goals;

val ld_recursive_combined_inside =
  let
    val (args,body) = strip_abs ld_recursive_combined_candidate
    val [current,saved,alternatives] = strip_conj body
    val (ws,b) = strip_exists (fst(dest_disj alternatives))
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n" and code = named "code"
  in list_mk_abs(args,list_mk_conj [current,saved,
       list_mk_exists(ws,mk_conj(b,``SUC ^n < LENGTH ^code``))]) end;

Theorem ld_recursive_combined_prefix_next:
  o1_ctx_shape CS /\
  (^ld_recursive_combined_inside) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  qspec_then `\E astk gstk savedkeys ta AP AG tn fn i s.
    (^ld_indexed_saved_geometry) lo E astk gstk savedkeys /\ alloca_inv ta /\
    ^ld_stopped_source`
    mp_tac ld_recursive_witness_prefix_next >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (conj_tac >- first_assum ACCEPT_TAC >>
     conj_tac >-
       (qpat_assum `?astk gstk. _` mp_tac >>
        rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
        CONV_TAC (REDEPTH_CONV BETA_CONV) >>
        pure_rewrite_tac [CONJ_ASSOC] >> disch_then ACCEPT_TAC) >>
     rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_tac >>
  (conj_tac
   >- (`alloca_inv z` by
         metis_tac[venomMemPropsTheory.alloca_inv_step_inst] >>
       qpat_x_assum `alloca_inv z` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
       simp[venomMemDefsTheory.alloca_inv_def,
         venomMemDefsTheory.allocas_non_overlapping_def,
         venomMemDefsTheory.alloca_next_valid_def])) >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  disj1_tac >> pop_assum mp_tac >> simp[CONJ_ASSOC]
QED


Theorem ld_historical_combined_operational[local]:
  ptr_discipline lo CS vs0 /\
  (^ld_historical_combined_candidate) vs0 CT stk un gn j t ==>
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t
Proof
  disch_then (CONJUNCTS_THEN2 assume_tac mp_tac) >> BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  disch_then (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- (disj1_tac >> pop_assum mp_tac >> rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (fn th => assume_tac (CONJUNCT1 th) >>
        assume_tac (CONJUNCT2 th)) >>
      conj_tac
      >- (qpat_assum `(_ /\ _) /\ alloca_inv ta` mp_tac >>
          rpt (FIRST [disch_then ACCEPT_TAC,
                      disch_then (ACCEPT_TAC o CONJUNCT2),
                      ho_match_mp_tac MONO_AND, ho_match_mp_tac MONO_EXISTS,
                      ho_match_mp_tac MONO_ALL, ho_match_mp_tac MONO_IMP,
                      conj_tac, gen_tac])) >>
      RULE_L_ASSUM_TAC CONJUNCTS >>
      `!n. s.vs_inst_idx = SUC n ==>
        ~(pure_decode_opcode (EL n bb.bb_instructions).inst_opcode \/
          MEM (EL n bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by simp[] >>
      drule_all ld_source_history_after_nonwindow >> disch_then ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

(* As with ld_entry_geometry_history_goal, specialize only the rule's two
   environment parameters; the five raw projected clause terms stay intact. *)
val ld_recursive_combined_entry_fixed_goal =
  let val (v0::ct::rest,b) = strip_forall ld_recursive_combined_entry_goal
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end;

val ld_combined_entry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_combined_entry_fixed_goal``;

Theorem ld_recursive_combined_entry_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_entry_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> RULE_L_ASSUM_TAC CONJUNCTS >>
  mp_tac ld_historical_combined_entry_clause_static >>
  (impl_tac >- simp[]) >>
  disch_tac >> rpt gen_tac >> strip_tac >>
  irule ld_historical_combined_operational >> BETA_TAC >>
  conj_tac
  >- (qpat_assum `lo = vs0.vs_alloca_next` SUBST1_TAC >>
      irule lowerDloadReachableFloorTheory.ld_o1_src_inv_frontier_discipline_static >>
      simp[] >> qexists_tac `D` >> first_assum ACCEPT_TAC) >>
  first_x_assum irule >> simp[]
QED

Theorem ld_recursive_combined_entry_clause:
  ^ld_combined_entry_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_entry_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

(* Restrict the operational combined candidate to the same ordinary opcodes.
   Keep the zero/opcode facts beside the base normal data, so the producer's
   fixed saved indices and changing anchor remain separate conjuncts. *)
fun ld_combined_restriction restriction =
  let
    val (args,body) = strip_abs ld_recursive_combined_candidate
    val [current,saved,alternatives] = strip_conj body
    val (ws,b) = strip_exists (fst(dest_disj alternatives))
    val ((base_saved,anchor),stopped) = (dest_conj (fst(dest_conj b)),snd(dest_conj b))
    val (base,slice) = dest_conj base_saved
    val (_,ordinary) = strip_abs restriction
    val (_,ob) = strip_exists ordinary
    val restriction = snd(dest_conj ob)
  in list_mk_abs(args,list_mk_conj [current,saved,
       list_mk_exists(ws,mk_conj(mk_conj(mk_conj(mk_conj(base,restriction),slice),anchor),stopped))]) end;

val ld_recursive_combined_ordinary_zero =
  ld_combined_restriction ld_recursive_ordinary_zero;

Theorem ld_recursive_combined_singleton_next[local]:
  !ops. (^ld_singleton_next_callback) /\
  (!op. MEM op ops ==> op <> DLOAD /\ op <> DLOADBYTES /\ op <> INVOKE) ==>
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^(ld_combined_restriction ld_recursive_singleton_zero)) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  gen_tac >> disch_tac >>
  qspec_then `ops` mp_tac ld_recursive_singleton_next_witness >>
  impl_tac >- first_assum ACCEPT_TAC >> disch_tac >>
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `!R Q. _ ==> _`
    (qspecl_then [`\E astk gstk savedkeys.
      (^ld_indexed_saved_geometry) lo E astk gstk savedkeys`, `alloca_inv`] mp_tac) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      qpat_assum `?astk gstk. _` mp_tac >>
      rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)])) >>
  disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  pop_assum mp_tac >> pure_rewrite_tac [CONJ_ASSOC] >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) assume_tac) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_ordinary_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_ordinary_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `^ld_ordinary_opcodes` mp_tac ld_recursive_combined_singleton_next >>
  (impl_tac >-
    (conj_tac >- (rpt gen_tac >> MATCH_ACCEPT_TAC ld_normal_ordinary_next_backward) >>
     simp[MEM] >> rpt strip_tac >> gvs[])) >>
  disch_then ACCEPT_TAC
QED

val ld_restore_ordinary_opcodes = ``SETFMP :: ^ld_ordinary_opcodes``;
val ld_recursive_combined_restore_ordinary_zero =
  ld_combined_restriction (ld_recursive_opcode_zero ld_restore_ordinary_opcodes);

Theorem ld_restore_ordinary_next_callback[local]:
  ^(subst [``ops:opcode list`` |-> ld_restore_ordinary_opcodes] ld_singleton_next_callback)
Proof
  rpt gen_tac >> disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  Cases_on `i.inst_opcode = SETFMP`
  >- (drule_all ld_normal_restore_backward >> strip_tac >>
      qexists_tac `s'` >> simp[] >>
      irule ld_normal_nonalloca_next >> simp[] >> metis_tac[]) >>
  `MEM i.inst_opcode ^ld_ordinary_opcodes` by fs[Once MEM] >>
  drule_all ld_normal_ordinary_next_backward >> disch_then (irule o SPEC_ALL)
QED

Theorem ld_recursive_combined_restore_ordinary_next[local]:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_restore_ordinary_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `^ld_restore_ordinary_opcodes` mp_tac ld_recursive_combined_singleton_next >>
  (impl_tac >-
    (conj_tac >- ACCEPT_TAC ld_restore_ordinary_next_callback >>
     simp[MEM] >> rpt strip_tac >> gvs[])) >>
  disch_then ACCEPT_TAC
QED

val ld_recursive_combined_external_zero =
  ld_combined_restriction ld_recursive_external_zero;

Theorem ld_recursive_combined_external_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_external_zero) vs0 CT stk un gn j t /\
  ~is_terminator j.inst_opcode /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  qspec_then `^ld_external_opcodes` mp_tac ld_recursive_combined_singleton_next >>
  (impl_tac >-
    (conj_tac >- ACCEPT_TAC ld_external_next_callback >>
     simp[MEM] >> rpt strip_tac >> gvs[])) >>
  disch_tac >> strip_tac >> first_x_assum irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `(^ld_recursive_combined_external_zero) _ _ _ _ _ _ _` mp_tac >>
  BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  asm_rewrite_tac[] >>
  drule ld_external_opcode_nonwindow >> strip_tac >>
  drule_all ld_source_guard_nonwindow >> disch_then ACCEPT_TAC
QED

val ld_recursive_combined_bytes_complete =
  ld_combined_restriction ld_recursive_bytes_complete;

val ld_combined_bytes_header = ``
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_bytes_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_combined_bytes_next_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_bytes_header)
Proof
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspecl_then [`\E astk gstk savedkeys.
    (^ld_indexed_saved_geometry) lo E astk gstk savedkeys`, `alloca_inv`]
    mp_tac ld_recursive_bytes_next_witness_static >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      qpat_assum `?astk gstk. _` mp_tac >>
      rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)])) >>
  disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  pop_assum mp_tac >> pure_rewrite_tac [CONJ_ASSOC] >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) assume_tac) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_bytes_next:
  ^ld_combined_bytes_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_bytes_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val ld_recursive_combined_load_complete =
  let
    val (args,b) = strip_abs ld_recursive_geometry_load_complete
    val [_,_,normal] = strip_conj b
    val (ws,nb) = strip_exists normal
    val (base_anchor,restriction) = dest_conj nb
    val (base,_) = dest_conj base_anchor
    val base_restriction = list_mk_abs(args,
      list_mk_exists(ws,mk_conj(base,restriction)))
  in ld_combined_restriction base_restriction end;

val ld_combined_load_header = ``
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  mem_inv dload_offset_ok CS vs0 /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_load_complete) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)``;

Theorem ld_recursive_combined_load_next_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_load_header)
Proof
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  qspec_then `\E astk gstk savedkeys.
    (^ld_indexed_saved_geometry) lo E astk gstk savedkeys`
    mp_tac ld_recursive_geometry_load_next_witness_static >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      qpat_assum `?astk gstk. _` mp_tac >>
      rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      CONV_TAC (REDEPTH_CONV BETA_CONV) >>
      disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
      rpt conj_tac >> first_assum ACCEPT_TAC])) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  BETA_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(?astk gstk. _) \/ _`
    (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- (disj1_tac >> pop_assum mp_tac >> rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_load_next:
  ^ld_combined_load_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_load_next_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val ld_recursive_combined_block_fixed_goal =
  let val (v0::ct::rest,b) = strip_forall ld_recursive_combined_block_goal
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end;

val ld_combined_block_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  ^ld_recursive_combined_block_fixed_goal``;

Theorem ld_recursive_combined_block_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_block_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> rpt gen_tac >> strip_tac >>
  `~(^ld_recursive_decode_tail) fn inst s` by
    (strip_tac >> drule ld_recursive_decode_tail_window >> simp[]) >>
  drule_all ld_recursive_combined_saved_forget >> disch_tac >>
  `alloca_inv s /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st)` by
    (qpat_assum `(^ld_recursive_combined_candidate) _ _ _ _ _ _ _`
       (mp_tac o BETA_RULE) >>
     disch_then (fn th => assume_tac (CONJUNCT1 th) >>
                         assume_tac (CONJUNCT1 (CONJUNCT2 th))) >>
     asm_rewrite_tac []) >>
  `alloca_inv s'` by
    (irule venomMemPropsTheory.alloca_inv_step_inst >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any)) >>
  `alloca_inv s1` by
    (qpat_assum `enters_block fn s' s1` mp_tac >>
     qpat_assum `alloca_inv s'` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     rpt strip_tac >> drule ld_enters_block_allocation_fields >> strip_tac >>
     gvs[venomMemDefsTheory.alloca_inv_def,
         venomMemDefsTheory.allocas_non_overlapping_def,
         venomMemDefsTheory.alloca_next_valid_def] >> metis_tac[]) >>
  qspecl_then [`\E astk gstk savedkeys.
    (^ld_indexed_saved_geometry) lo E astk gstk savedkeys`, `alloca_inv`]
    mp_tac ld_recursive_block_clause_witness_static >>
  (impl_tac >- simp[]) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  RULE_ASSUM_TAC BETA_RULE >>
  disch_then drule_all >>
  disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  pop_assum mp_tac >> pure_rewrite_tac [CONJ_ASSOC] >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) assume_tac) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_block_clause:
  ^ld_combined_block_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_block_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

val ld_recursive_combined_alloca_zero =
  ld_combined_restriction ld_recursive_alloca_zero;

Theorem ld_recursive_combined_alloca_next:
  ptr_discipline lo CS vs0 /\ o1_ctx_shape CS /\
  mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (^ld_recursive_combined_alloca_zero) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspecl_then [`\E astk gstk savedkeys.
    (^ld_indexed_saved_geometry) lo E astk gstk savedkeys`, `alloca_inv`]
    mp_tac ld_recursive_alloca_next_witness >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >-
    (rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
      qpat_assum `?astk gstk. _` mp_tac >>
      rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      CONV_TAC (REDEPTH_CONV BETA_CONV) >>
      disch_then (assume_tac o CONJUNCT1 o CONJUNCT1) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      gen_tac >> disch_tac >>
      ho_match_mp_tac lowerDloadReturnSnapshotTheory.ld_indexed_saved_geometry_transport >>
      conj_tac >- first_assum (ACCEPT_TAC o CONJUNCT2) >>
      rpt strip_tac >> first_x_assum irule >>
      qexistsl [`bs`, `sz`] >>
      irule lowerDloadSavedGeometryTheory.ld_saved_geometry_root_inclusion >>
      goal_assum (drule_at Any) >> first_assum ACCEPT_TAC])) >>
  disch_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  pop_assum mp_tac >> pure_rewrite_tac [CONJ_ASSOC] >>
  disch_then (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) assume_tac) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

val ld_recursive_combined_call_fixed_goal =
  let val (v0::ct::rest,b) = strip_forall ld_recursive_combined_call_goal
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end;

val ld_combined_call_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_combined_call_fixed_goal``;

Theorem ld_recursive_combined_call_clause_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_call_header)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (SIMP_RULE pure_ss [IMP_CLAUSES, AND_CLAUSES] (BETA_RULE
    (Q.INST [`b` |-> `T`, `need_history` |-> `T`]
       ld_recursive_guarded_call_clause_static))) >>
  impl_tac >- asm_rewrite_tac[] >> disch_tac >>
  rpt gen_tac >> disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >>
  `~(^ld_recursive_decode_tail) caller inv' s` by
    (strip_tac >> drule ld_recursive_decode_tail_window >> simp[]) >>
  qspecl_then [`vs0`, `CT`, `stk`, `tn`, `caller`, `inv'`, `s`]
    (mp_tac o BETA_RULE) ld_recursive_combined_base_forget >>
  RULE_ASSUM_TAC BETA_RULE >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_tac >>
  rule_assum_tac BETA_RULE >>
  qpat_x_assum `!stk tn caller inv s nm ops callee args cs s1 inst. _`
    (qspecl_then [`stk`, `tn`, `caller`, `inv'`, `s`, `nm`, `ops`, `callee`,
      `args`, `cs`, `s1`, `inst`] mp_tac) >>
  impl_tac >- (asm_rewrite_tac[]) >>
  disch_tac >> RULE_L_ASSUM_TAC CONJUNCTS >> BETA_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(?astk gstk. _) \/ _`
    (DISJ_CASES_THEN2 (fn th => disj1_tac >> ACCEPT_TAC th) assume_tac) >>
  disj2_tac >> disj1_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_call_clause:
  ^ld_combined_call_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_call_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED

val ld_recursive_combined_return_zero = ld_call_zero ld_recursive_combined_base;

(* Opcode/supply inversion only: independent of recursive witness packaging. *)
Theorem ld_supply_intret_anchor[local]:
  ptr_discipline floor CS vs0 /\ MEM fn CS.ctx_functions /\
  MEM i (fn_insts fn) /\ lower_dload_inst_supply a1 i = (code,a2) /\
  MEM j code /\ step_inst fuel CT j t = IntRet ret tend ==>
  j = i /\ i.inst_opcode = RET /\ code = [i] /\ a2 = a1 /\
  j.inst_opcode = RET /\ tend = t /\ ret.iret_adopt_fmp = NONE
Proof
  strip_tac >>
  drule o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >> strip_tac >>
  `j = i` by
    (drule o1ContractLowerDloadTheory.lower_dload_inst_supply_control >>
     disch_then irule >> fs[is_terminator_def]) >>
  drule_all lowerDloadSourceInterfaceTheory.ld_ctx_ptr_excluded_opcodes >> strip_tac >>
  `i.inst_opcode = RET` by
    (qpat_assum `MEM j.inst_opcode _` mp_tac >>
     qpat_assum `~MEM i.inst_opcode _` mp_tac >>
     qpat_assum `j = i` SUBST1_TAC >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[] >> metis_tac[]) >>
  `code = [i] /\ a2 = a1` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     simp[lower_dload_inst_supply_def]) >>
  `j.inst_opcode = RET /\ tend = t /\ ret.iret_adopt_fmp = NONE` by
    (qpat_assum `step_inst fuel CT j t = _` mp_tac >>
     qpat_assum `j = i` mp_tac >> qpat_assum `i.inst_opcode = RET` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     `i.inst_opcode <> INVOKE` by simp[] >>
     drule step_inst_non_invoke >>
     disch_then (qspecl_then [`fuel`, `CT`, `t`] mp_tac) >>
     gvs[] >> simp[step_inst_base_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  asm_rewrite_tac[]
QED

val ld_combined_return_anchor_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next /\
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t /\
  step_inst fuel CT j t = IntRet ret tend ==>
  (^ld_recursive_combined_return_zero) vs0 CT stk un gn j t /\
  j.inst_opcode = RET /\ tend = t /\ ret.iret_adopt_fmp = NONE``;

Theorem ld_recursive_combined_return_anchor_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_combined_return_anchor_header)
Proof
  reverse (BETA_TAC >> strip_tac >>
    drule o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >> strip_tac)
  >- (`(^ld_recursive_decode_tail) gn j t` by
        (BETA_TAC >> qexists_tac `bb` >> asm_rewrite_tac[]) >>
      drule ld_recursive_decode_tail_window >>
      fs[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def])
  >- (drule_all ld_revert_pair_interval_step >>
      disch_then (qspecl_then [`t`, `tend`, `ret`, `fuel`, `CT`] mp_tac) >>
      simp[]) >>
  `MEM j code` by
    (qpat_x_assum `code <> []` mp_tac >>
     qpat_x_assum `j = _` mp_tac >>
     TRY (qpat_x_assum `n < LENGTH code` mp_tac) >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     Cases_on `code` >> simp[] >>
     Cases_on `n` >> simp[] >> metis_tac[MEM_EL]) >>
  `MEM i (fn_insts fn)` by
    (qpat_assum `active_inst fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `?floor. ptr_discipline floor CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_src_inv_def] >> metis_tac[]) >>
  `MEM fn CS.ctx_functions` by asm_rewrite_tac[MEM_APPEND, MEM] >>
  drule_all ld_supply_intret_anchor >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >>
       qpat_x_assum `n < LENGTH code` mp_tac >>
       qpat_x_assum `code = [i]` SUBST_ALL_TAC >> simp[] >> NO_TAC) >>
  reverse conj_tac >- asm_rewrite_tac[] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`astk`, `gstk`, `k`, `L`, `AP`, `AG`, `tn`, `fn`, `i`,
    `s`, `ta`, `ua`, `V`, `U`, `E`, `H`, `BP`, `BH`, `live`, `keys`, `A`,
    `suspended`, `f`, `fa`, `fb`, `bb`, `gb`, `a0`, `a1`, `a2`, `a3`,
    `pre`, `post`, `p`, `code`, `tail`, `bpre`, `bpost`, `qpre`, `qpost`,
    `supports`, `savedkeys`, `s0`, `n`] >>
  asm_rewrite_tac [] >> simp[] >>
  qexistsl_tac [`cpre`, `cpost`, `gpre`, `gpost`, `observed`, `out`] >>
  asm_rewrite_tac []
QED

Theorem ld_recursive_combined_return_anchor:
  ^ld_combined_return_anchor_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_combined_return_anchor_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Exposed normal witnesses: no existential repackaging before paired pop. *)
val ld_combined_return_witness =
  let
    val (_,body) = strip_abs ld_recursive_combined_return_zero
    val (_,rest) = dest_conj body
    val (_,normal) = dest_conj rest
  in snd (strip_exists normal) end;

val ld_paired_return_pop_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next /\
  ^ld_combined_return_witness /\ astk = sf::astail /\ gstk = tf::gtail /\
  i.inst_opcode = RET /\ ret.iret_adopt_fmp = NONE /\
  step_inst fuel CT i t = IntRet ret t /\
  bind_outputs tf.lf_inst.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state tf.lf_state t)) = SOME t' ==>
  ?s' fuelS.
    step_inst fuel CS i s = IntRet ret s /\
    bind_outputs sf.lf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state sf.lf_state s)) = SOME s' /\
    step_inst fuelS CS sf.lf_inst sf.lf_state = OK s' /\
    (!inst'. active_inst sf.lf_fn inst'
       (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx) ==>
     ld_annotated_reachable vs0 CS astail k sf.lf_local sf.lf_params
       (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs)))
       (tn with t_var := DRESTRICT sf.lf_tvar
         (COMPL (set sf.lf_inst.inst_outputs)))
       sf.lf_fn inst' (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)) /\
    ld_owned_vars {v | v IN EL 0 supports /\ ~retpc_var sf.lf_fn v} E
      (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs)))
      (DRESTRICT tf.lf_prov (COMPL (set tf.lf_inst.inst_outputs)))
      (entry_taint with t_var := DRESTRICT sf.lf_tvar
        (COMPL (set sf.lf_inst.inst_outputs)))
      (entry_taint with t_var := DRESTRICT tf.lf_tvar
        (COMPL (set tf.lf_inst.inst_outputs))) s' t'``;

Theorem ld_recursive_paired_return_pop_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_paired_return_pop_header)
Proof
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >> simp[] >> NO_TAC) >>
  qpat_x_assum `t = ta` SUBST_ALL_TAC >>
  qpat_x_assum `astk = sf::astail` SUBST_ALL_TAC >>
  qpat_x_assum `gstk = tf::gtail` SUBST_ALL_TAC >>
  `?floor. ptr_discipline floor CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_src_inv_def] >> metis_tac[]) >>
  `MEM fn CS.ctx_functions` by asm_rewrite_tac[MEM_APPEND, MEM] >>
  `MEM i (fn_insts fn)` by
    (qpat_assum `active_inst fn i s` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `opaque_use_ok fn` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `MEM fn CS.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
  `~(pure_decode_opcode i.inst_opcode \/
     MEM i.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT])` by
    gvs[decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def] >>
  `taint_ok fn tn i s` by
    (drule_all lowerDloadReachableDisciplineTheory.ld_annotated_taint_ok_nonwindow >> simp[]) >>
  `?P. !g. MEM g CS.ctx_functions ==> fn_ptr_ok P g` by
    (qpat_assum `ptr_discipline floor CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[ptr_discipline_def, EVERY_MEM] >> metis_tac[]) >>
  `fn_ptr_ok P fn` by metis_tac[] >>
  `FDOM AG SUBSET fn_pv P fn` by
    (drule_all lowerDloadProvenanceSupportTheory.ld_annotated_prov_support >> simp[]) >>
  drule ld_normal_data_frame >> strip_tac >>
  `ld_owned_vars {v | v IN V /\ ~retpc_var fn v} E AG BH tn ua s ta` by
    (drule lowerDloadCoverageInvariantTheory.ld_frame_data_vars >>
     asm_rewrite_tac[]) >>
  `!v. v IN V ==> (lookup_var v s = NONE <=> lookup_var v ta = NONE)` by
    (drule lowerDloadCoverageInvariantTheory.ld_frame_data_definedness >> simp[]) >>
  `!v. MEM (Var v) i.inst_operands ==> v IN V` by
    (rpt strip_tac >> asm_rewrite_tac[] >>
     irule lowerDloadSourceInterfaceTheory.ld_original_operand_support >>
     goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  qpat_assum `!q. q < LENGTH (sf::astail) ==> ld_saved_embedded _ _ _ _ _ _ _ /\ _`
    (qspec_then `0` mp_tac) >>
  simp_tac (srw_ss()) [LENGTH, EL, DROP] >> strip_tac >>
  (
  `sf.lf_inst.inst_outputs = tf.lf_inst.inst_outputs` by simp[] >>
  drule_all lowerDloadOpaqueExecutionTheory.ld_nonopaque_ret_resumed_owned_backward >>
  disch_then (qspecl_then [`fuel`, `CS`] strip_assume_tac) >>
  `bind_outputs sf.lf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state sf.lf_state s)) = SOME s'` by
    (qpat_assum `ret.iret_adopt_fmp = NONE` mp_tac >>
     qpat_assum `bind_outputs _ _ (merge_callee_state sf.lf_state s) = SOME s'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[adopt_return_fmp_def]) >>
  drule_all lowerDloadOperationalClosureTheory.ld_annotated_return_pop >>
  strip_tac >>
  qexistsl_tac [`s'`, `fuelS`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `ld_owned_vars _ _ (DRESTRICT _ _) _ _ _ _ _` mp_tac >>
  qpat_x_assum `HD supports = _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[EL])
QED

Theorem ld_recursive_paired_return_pop:
  ^ld_paired_return_pop_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_paired_return_pop_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Common-state RETURN interface audit. This is a TERM, not an asserted theorem.
   The antecedent consumes paired_pop's premises and its opened result, PLUS
   the combined candidate's outer current/saved validity context (which paired_pop
   itself does not need). s'/t' are not independently chosen again. The final combined-candidate output
   includes configured successor, tail certificates, origin and validity; normal
   data is also exposed explicitly to prevent a hidden unrelated witness. *)
val ld_proposed_combined_return_restore =
  let
    val (pre,pop) = dest_imp (concl ld_recursive_paired_return_pop)
    val (popvars,popbody) = strip_exists pop
    val result = ``
      let keepS = COMPL (set sf.lf_inst.inst_outputs);
          keepT = COMPL (set tf.lf_inst.inst_outputs) in
      let owners = {owner | ?bs sz.
            ld_live astail sf.lf_local sf.lf_params
              (DRESTRICT sf.lf_prov keepS) (owner,(bs,sz))} in
      ?floor.
        owners SUBSET live /\
        ld_normal_data CS sf.lf_fn (HD supports)
          {v | v IN HD supports /\ ~retpc_var sf.lf_fn v}
          lo (DRESTRICT E owners) sf.lf_local tf.lf_local
          sf.lf_params tf.lf_params
          (DRESTRICT sf.lf_prov keepS) (DRESTRICT tf.lf_prov keepT)
          (tn with t_var := DRESTRICT sf.lf_tvar keepS)
          (un with t_var := DRESTRICT tf.lf_tvar keepT) s' t'
          astail owners (HD savedkeys) (32 * SUM (MAP CARD (TL suspended)))
          (HD suspended) (TL suspended) gtail floor /\
        (^ld_indexed_saved_geometry) lo (DRESTRICT E owners)
          astail gtail (TL savedkeys) /\ alloca_inv t' /\
        (?j'. active_inst tf.lf_fn j'
          (t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx)) /\
        (!j'. active_inst tf.lf_fn j'
          (t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx) ==>
          (^ld_recursive_combined_candidate) vs0 CT
            (MAP (\g. (g.lf_fn,g.lf_inst,g.lf_state,g.lf_tvar)) gtail)
            (un with t_var := DRESTRICT tf.lf_tvar keepT)
            tf.lf_fn j' (t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx))``
    val inputs = free_vars pre @ popvars
    fun align tm = subst (List.mapPartial (fn v =>
      case List.find (fn w => fst(dest_var w) = fst(dest_var v) andalso
                             type_of w = type_of v) inputs of
        NONE => NONE | SOME w => SOME (v |-> w)) (free_vars tm)) tm
    (* paired_pop deliberately needs no target validity. Restoration does:
       retain precisely the outer context of the already-opened candidate. *)
    val (args,body) = strip_abs ld_recursive_combined_return_zero
    val (current,rest) = dest_conj body
    val (saved,_) = dest_conj rest
    val actuals = map (fn v =>
      case List.find (fn w => fst(dest_var w) = fst(dest_var v) andalso
                             type_of w = type_of v) inputs of
        SOME w => w | NONE => v) args
    val context = subst (ListPair.map (fn (v,w) => v |-> w)
      (args,actuals)) (mk_conj(current,saved))
    val obligation = mk_imp(list_mk_conj [pre,popbody,context],align result)
  in list_mk_forall(free_vars obligation,obligation) end;

(* COMPLETE AUDIT for the term above (supersedes the old proposed geometry-only
   restoration term, not any theorem). No new invariant or hypothesis is added.

   Common results: s',t' and fuelS are paired_pop's opened witnesses. sf/tf are
   saved heads; supports'=TL supports, savedkeys'=TL savedkeys, suspended'=
   TL suspended, astk'=astail, gstk'=gtail. Caller fn=sf.lf_fn, target fn=tf.lf_fn,
   V=HD supports, U=V minus retpc. L/H=sf/tf.lf_local; AP/BP=sf/tf.lf_params;
   AG/BH are saved provenance restricted off their output lists. These lists
   are equal, not merely same length. keys=HD savedkeys; A=HD suspended;
   d=32*SUM(MAP CARD(TL suspended)). E'=DRESTRICT E owners. Both taints retain
   CURRENT callee nonvariable fields and use restricted SAVED variable maps.
   floor comes only from saved_geometry_head_consume, not the callee floor.

   NormalData clauses (definition line references):
   11 embedding/params/provenance: saved_embedded_return_layout, saved params/
      prov, bind_outputs_vars_only; restrict support with frame_embedding_support,
      owned_params_support and owned_selection_support. All selected head roots
      survive by owners' definition. The paired_pop owned-vars result uses
      entry_taint wrappers; owned_vars_tvar_cong converts to current-global masks,
      and owned_vars_support restricts E. Full V definedness (including retpc)
      is explicitly saved at candidate:79-81. Need a small successful-binding
      definedness transport lemma: equal output lists and same values make output
      lookups equal; outside outputs merge retains saved vars. Existing local
      ld_fold_bind_lookup is not exported. tailMergeStepTheory already exports
      bind_outputs_lookup_outside and bind_outputs_lookup_position (the latter
      needs ALL_DISTINCT outs). Check the function shape's output distinctness
      before reusing that pair; do not duplicate their lemmas. The whole-support
      equivalence packaging is semantic glue, NOT missing saved evidence.
   11 shared-state: CURRENT frame_data gives callee ld_shared_state. The candidate
      at 123-131 saves precisely the nine retained environment equalities; it
      does NOT save a full ld_shared_state of the caller. Thus the new
      ld_shared_state_return_restore is too strong on its first premise to apply
      directly! Its implementation needs only this slice. A slice-premise
      boundary (or approved generalization; frozen task forbids changing existing
      statements) is needed; do not invent saved global agreement. No invariant
      refinement is necessary because merge takes global fields from callee.
   12 owner inclusion: any restricted active provenance selection is an owners
      root by definition. 13-18 lower/no-wrap/separation inherit current normal
      data after proving owners SUBSET live and site_entry_restrict.
   19-20 bytes: ld_call_return_memory at CURRENT tn.t_mem/un.t_mem and s/t,
      with the common successful bindings and owners SUBSET live.
   21 account and 23 target bounds: ld_return_geometry requires current stack
      bound, saved head embedding/account, lo<=saved target frontier, and the
      two common bindings. Saved geometry supplies the lower frontier premise.
      Its d uses the OLDER suspended charge, not current callee A.
   22 charge is definitional. 24 floor and 29-30 representation: saved_geometry_
      head_consume on target binding; restrict E with site_entry_restrict and
      owners. No old memory is restored.
   25 live lower: resumed source annotation from paired_pop (at successor),
      current lower facts on inherited roots. 27-28 endpoints: source via
      ld_annotated_live_endpoint of that resumed annotation; target via
      ld_paired_live_endpoints using saved head layout/params/prov and surviving
      tail embeddings with ld_return_geometry bounds. Binding/successor only
      updates vars/index, so frontiers are identical. Source bs must be aligned
      with E by owned selections and uniqueness of FLOOKUP E; target bound alone
      proves no source endpoint.
   31-32 var masks: candidate:82-85 saves pointwise count-32 bounds. DRESTRICT
      gives the old mask or {}; op_taint Var ignores all nonvariable fields.
   33-34 global masks: current normal_data_masks, unchanged t_var updates.
   35-41 envelope: candidate:135-143 saves the ACTUAL value envelope disjunction,
      not merely LIST_REL selections. Merge/bind retain caller params.
      ld_owned_value_support transports each parameter owner because parameters
      remain roots of owners. Entry/no-params alternative is unchanged.
   42 gas: current normal_data_companions and merge/bind field equations.
   43-45 off-address: current companions are indexed at s.vs_call_ctx.cc_address;
      restored caller address is sf.lf_state.vs_call_ctx.cc_address. Need explicit
      equality along source saved setup/origin and frame_reach. OperationalClosure
      ld_annotated_return_pop yields actual setup; ld_stack_origin_setup_eq
      aligns s0; RunnerBoundary ld_setup_callee_call_ctx, ld_step_ok_call_ctx,
      ld_enters_block_call_ctx give a small frame_reach context-preservation
      induction. No such frame_reach theorem found. Without it direct reuse of
      off-address companions has an unproved address-index premise.

   Survivors SUBSET live: restricted head roots are old head roots by
   ld_restrict_selected; deeper tail selections were already saved stack roots
   of CURRENT callee. Current normal_data includes every such root. Must prove
   this inclusion explicitly, not assume it from a relation over active locals.
   Tail saved_embedded_restrict / saved_stack_restrict then use those selected
   roots; indexed saved geometry uses saved_geometry_return_tail. Other tail
   metadata is unchanged and index q becomes SUC q. Its parameter VALUE envelope
   needs owned_value_support, not just saved_embedded_restrict. Retained supports,
   original INVOKE certificates, origin and nine-field equalities do not change.

   alloca_inv t' follows from saved target validity in the combined candidate,
   ld_bind_outputs_allocas and retained allocation frontier. alloca_inv of each
   older saved state is unchanged; alloca_inv at the new anchor is the same
   restored t' up to index. There is no inference from callee validity at its
   larger frontier.

   Configured successor: saved INVOKE singleton certificate retains actual
   pre/p/post/tail and supply boundaries. Source and target bindings retain
   bb/prev/index (ld_invoke_bind_control); set each index to the respective SUC.
   wf_function plus ld_invoke_bind_successor supplies an actual target j'.
   Re-split post supply at the next source instruction using existing segment
   lemmas; ordinary configured successor machinery or its proof prefix must be
   reused, not an existential implication from an already packaged successor.
   If source successor enters revert-forward, construct existing exceptional
   alternative instead of claiming normal_data persists through its later copy.
   Source annotation is paired_pop's universal successor result. Resumed origin
   is the saved source origin. Normal phase zero sets ta=t' advanced, ua=resumed
   un, n=0 and uses exactly the restored/restricted data above.

   Minimum semantic gaps identified: (1) saved-nine-field/current-global shared
   merge interface; (2) successful-bind full-support definedness; (3) source
   frame_reach call-context/address preservation from saved setup. Remaining
   root inclusion/restriction, restored endpoints, masks/envelope, validity and
   configured successor are proof/packaging obligations, not missing invariant
   conjuncts. None has been asserted here. In particular do not start an omnibus
   restoration proof before review schedules these gaps. *)

(* The return-root boundary consumes the current normal witness, not a saved
   caller memory snapshot. No new normal-data witness is selected here. *)
Theorem ld_normal_return_owner_subset:
  ld_normal_data CS fn V U lo E L H AP BP AG BH tn un s t
    (sf::astail) live keys d A suspended gstk floor ==>
  {owner | ?bs sz. ld_live astail sf.lf_local sf.lf_params
    (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs)))
      (owner,(bs,sz))} SUBSET live
Proof
  strip_tac >> irule ld_return_owner_subset >>
  drule ld_normal_data_geometry >> simp[] >> metis_tac[]
QED



(* The data-only pop theorem omits validity; this consumer uses the restored
   specification's retained outer context, with no second choice of states. *)
val ld_return_restored_validity =
  let
    val (vars,body) = strip_forall ld_proposed_combined_return_restore
    val (pre,_) = dest_imp body
    val bound = hd (filter (fn v => fst(dest_var v) = "t'") vars)
  in list_mk_forall(vars,mk_imp(pre,``alloca_inv ^bound``)) end;

Theorem ld_recursive_return_restored_validity_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_return_restored_validity)
Proof
  BETA_TAC >> rpt gen_tac >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >> simp[] >> NO_TAC) >>
  qpat_x_assum `gstk = tf::gtail` SUBST_ALL_TAC >>
  qpat_x_assum `projected_stk = _` SUBST_ALL_TAC >>
  `alloca_inv tf.lf_state` by
    (qpat_x_assum `!f i st tv. MEM (f,i,st,tv) _ ==> alloca_inv st`
       (qspecl_then [`tf.lf_fn`, `tf.lf_inst`, `tf.lf_state`, `tf.lf_tvar`] mp_tac) >>
     simp[]) >>
  qpat_assum `bind_outputs _ _ _ = SOME t'`
    (mp_then Any assume_tac lowerDloadOwnershipTheory.ld_bind_outputs_allocas) >>
  qpat_assum `bind_outputs _ _ _ = SOME t'`
    (mp_then Any strip_assume_tac calleeTransportTheory.bind_outputs_shared_fields) >>
  qpat_x_assum `alloca_inv tf.lf_state` mp_tac >>
  fs[venomMemDefsTheory.alloca_inv_def,
     venomMemDefsTheory.allocas_non_overlapping_def,
     venomMemDefsTheory.alloca_next_valid_def,
     adopt_return_fmp_allocas, merge_callee_state_def]
QED

Theorem ld_recursive_return_restored_validity:
  ^ld_return_restored_validity
Proof
  mp_tac ld_recursive_return_restored_validity_static >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt (ho_match_mp_tac MONO_ALL >> gen_tac) >>
  disch_tac >> disch_tac >> first_x_assum irule >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

val ld_return_normal_prefix =
  let
    val (vars,body) = strip_forall ld_proposed_combined_return_restore
    val (pre,result) = dest_imp body
    val normalized = rhs (concl ((REWRITE_CONV [LET_THM] THENC DEPTH_CONV BETA_CONV) result))
    val (floors,clauses) = strip_exists normalized
    val prefix = list_mk_conj (List.take (strip_conj clauses,4))
  in list_mk_forall(vars,mk_imp(pre,list_mk_exists(floors,prefix))) end;

Theorem ld_recursive_return_normal_prefix_static:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_return_normal_prefix)
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (assume_tac o MATCH_MP ld_recursive_return_restored_validity_static) >>
  qpat_x_assum `_ /\ _` mp_tac >> BETA_TAC >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >> simp[] >> NO_TAC) >>
  qpat_x_assum `astk = sf::astail` SUBST_ALL_TAC >>
  qpat_x_assum `gstk = tf::gtail` SUBST_ALL_TAC >>
  Cases_on `savedkeys` >- gvs[] >>
  rename1 `LENGTH (sk::sktail) = LENGTH (sf::astail)` >>
  qmatch_goalsub_abbrev_tac `DRESTRICT E owners` >>
  `owners SUBSET live` by
    (unabbrev_all_tac >> drule ld_normal_return_owner_subset >> simp[]) >>
  qpat_assum `!q. q < LENGTH (sf::astail) ==> ld_saved_embedded _ _ _ _ _ _ _ /\ _`
    (qspec_then `0` mp_tac) >>
  simp_tac (srw_ss()) [LENGTH, prim_recTheory.LESS_0, EL, DROP, HD, TL] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!st. adopt_return_fmp ret st = st` by simp[adopt_return_fmp_def] >>
  qpat_assum `!st. adopt_return_fmp ret st = st`
    (fn th => rule_assum_tac (REWRITE_RULE [th])) >>
  `?floor. lo <= floor /\ allocas_from floor t' /\ floor <= t'.vs_alloca_next /\
    (!owner bs bt sz.
      ld_live astail sf.lf_local sf.lf_params
        (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))) (owner,(bs,sz)) /\
      ld_site_entry E owner bs bt sz ==>
      bt+sz <= floor \/ ?j. j NOTIN sk /\ FLOOKUP t'.vs_allocas j = SOME(bt,sz))` by
    (drule_all (BETA_RULE ld_saved_geometry_head_consume) >>
     disch_then (qspecl_then [`COMPL (set sf.lf_inst.inst_outputs)`, `ret`] mp_tac) >>
     simp[adopt_return_fmp_def]) >>
  qexists_tac `floor` >> conj_tac >- fs[Abbr `owners`] >>
  reverse conj_tac
  >- (reverse conj_tac >- first_assum ACCEPT_TAC >>
      pure_rewrite_tac [TL] >>
      drule (BETA_RULE ld_saved_geometry_return_tail) >>
      disch_then (qspecl_then [`owners`, `sf.lf_local`, `sf.lf_params`,
        `DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))`] mp_tac) >>
      simp[Abbr `owners`] >> metis_tac[]) >>
  suspend "normal_data"
QED

Resume ld_recursive_return_normal_prefix_static[normal_data]:
  qpat_x_assum `?sk' stn. _`
    (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `wf_function sf.lf_fn` by
    (qpat_x_assum `o1_ctx_shape CS` mp_tac >>
     simp[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!e. _ ==> o1_fn_shape CS e`
       (qspec_then `sf.lf_fn` mp_tac) >>
     simp[o1PassContractTheory.o1_fn_shape_def]) >>
  `active_inst sf.lf_fn sf.lf_inst sf.lf_state` by
    (irule lowerDloadProvenanceSupportTheory.ld_annotated_active_inst >> goal_assum (drule_at Any)) >>
  `?next. active_inst sf.lf_fn next
    (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)` by
    (irule o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_successor >>
     conj_tac >- asm_rewrite_tac [] >>
     qexistsl [`sf.lf_inst`, `ret`, `s`] >>
     simp[adopt_return_fmp_def]) >>
  qpat_x_assum `!inst'. active_inst sf.lf_fn inst' _ ==> _` drule >> strip_tac >>
  match_mp_tac ld_normal_data_assemble >>
  conj_asm1_tac >- suspend "frame_data" >>
  suspend "normal_clauses"
QED

Resume ld_recursive_return_normal_prefix_static[frame_data]:
  qpat_assum `tf.lf_inst = sf.lf_inst` (fn th => rewrite_tac [th]) >>
  `ld_shared_state tn un s t` by
    (drule ld_normal_data_frame >> strip_tac >>
     drule lowerDloadCoverageInvariantTheory.ld_frame_data_shared >> simp[]) >>
  `supports <> []` by
    (qpat_x_assum `LENGTH supports = LENGTH (sf::astail)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `supports` >> simp[]) >>
  `EL 0 supports = set (fn_ir_vars sf.lf_fn)` by
    (qpat_x_assum `HD supports = _` mp_tac >>
     qpat_x_assum `supports <> []` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> Cases_on `supports` >> simp[]) >>
  irule lowerDloadReturnRestoreTheory.ld_return_frame_data >>
  simp[GSYM MEMBER_NOT_EMPTY, Abbr `owners`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
  TRY (goal_assum (drule_at Any) >> NO_TAC)
  >- (qexists_tac `astail` >> REFL_TAC)
  >- (qexistsl_tac [`s`, `t`, `ret.iret_values`] >>
      asm_rewrite_tac [] >> conj_tac
      >- (qpat_x_assum `bind_outputs tf.lf_inst.inst_outputs _ _ = SOME t'` mp_tac >>
          asm_rewrite_tac []) >>
      qpat_x_assum `ld_shared_state tn un s t` mp_tac >>
      asm_rewrite_tac [])
  >- (qpat_x_assum `ld_saved_embedded _ E sk _ _ sf tf` mp_tac >>
      asm_rewrite_tac [] >> strip_tac >>
      goal_assum (drule_at Any)) >>
  qpat_x_assum `ld_owned_vars _ E (DRESTRICT _ _) _ _ _ s' t'` mp_tac >>
  qpat_x_assum `EL 0 supports = _` mp_tac >>
  qpat_x_assum `tf.lf_inst = sf.lf_inst` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[]
QED

Resume ld_recursive_return_normal_prefix_static[normal_clauses]:
  `dyn_floor CS s' = dyn_floor CS s` by
    (qpat_assum `ld_annotated_reachable vs0 CS (sf::astail) _ _ _ _ _ _ _ s` mp_tac >>
     qpat_assum `bind_outputs sf.lf_inst.inst_outputs _ _ = SOME s'` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     drule ctxLookupAgreeHelpersTheory.bind_outputs_initial_fmp >> strip_tac >>
     drule lowerDloadOwnershipTheory.ld_annotated_erasure >> strip_tac >>
     drule ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> strip_tac >>
     gvs[LIST_REL_CONS1, dyn_floor_def]) >>
  drule ld_normal_data_geometry >> strip_tac >>
  drule ld_normal_data_masks >> strip_tac >>
  drule ld_normal_data_memory >> strip_tac >>
  `ld_byte_rel (\a b. (a=b /\ a<lo) \/ (a=b /\ dyn_floor CS s' <= a /\ a < dimword (:256)) \/ ld_site_bytes (DRESTRICT E owners) owners a b)
    tn.t_mem un.t_mem (\a. read_memory a 1 s') (\b. read_memory b 1 t')` by
    (irule lowerDloadCallMemoryTheory.ld_call_return_memory >>
     goal_assum (drule_at Any) >> asm_rewrite_tac [] >>
     qexistsl [`ret`, `ret`] >> simp[adopt_return_fmp_def] >>
     goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
     asm_rewrite_tac [] >>
     qpat_x_assum `ld_byte_rel _ tn.t_mem ua.t_mem _ _` mp_tac >>
     asm_rewrite_tac []) >>
  simp_tac (srw_ss()) [] >>
  conj_tac
  >- (rpt strip_tac >> simp[Abbr `owners`, lowerDloadOwnershipTheory.ld_live_def,
        lowerDloadOwnershipTheory.ld_selected_def] >> metis_tac[]) >>
  conj_tac
  >- (map_every qx_gen_tac [`owner`, `bx`, `tx`, `sx`] >> strip_tac >>
      `owner IN live` by metis_tac[SUBSET_DEF] >>
      `ld_site_entry E owner bx tx sx` by
        fs[lowerDloadLifetimeTheory.ld_site_entry_restrict] >>
      qpat_x_assum `!owner bs bt sz. _ ==> _ /\ _ /\ _ < _ /\ _ < _`
        drule_all >> simp[]) >>
  conj_tac
  >- (map_every qx_gen_tac [`owner`, `other`, `bx`, `tx`, `sx`, `cx`, `dx`, `ex`] >>
      strip_tac >>
      `owner IN live /\ other IN live` by metis_tac[SUBSET_DEF] >>
      `ld_site_entry E owner bx tx sx /\ ld_site_entry E other cx dx ex` by
        fs[lowerDloadLifetimeTheory.ld_site_entry_restrict] >>
      qpat_x_assum `!owner other bs bt sz cs ct cz. _` drule_all >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_assum `dyn_floor CS s' = _` (fn th => rewrite_tac[th]) >>
      map_every qx_gen_tac [`owner`, `bx`, `tx`, `sx`] >> strip_tac >>
      `owner IN live` by metis_tac[SUBSET_DEF] >>
      `ld_site_entry E owner bx tx sx` by
        fs[lowerDloadLifetimeTheory.ld_site_entry_restrict] >>
      qpat_x_assum `!owner bs bt sz. _ ==> _ <= dyn_floor CS s /\ _` drule_all >>
      simp[]) >>
  qpat_assum `ld_saved_embedded _ E sk _ _ sf tf`
    (mp_then (Pat `ld_saved_embedded _ _ _ _ _ _ _`) mp_tac
      lowerDloadTargetGeometryTheory.ld_return_geometry) >>
  disch_then assume_tac >>
  `bind_outputs sf.lf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state sf.lf_state s)) = SOME s'` by
    simp[adopt_return_fmp_def] >>
  qpat_x_assum `!t_end t' suspended' sret s_end s'' ret n lo gstk. _` (fn th =>
    qpat_assum `bind_outputs _ _ (adopt_return_fmp ret _) = SOME s'`
      (mp_then (Pat `bind_outputs sf.lf_inst.inst_outputs _ _ = SOME _`) mp_tac th)) >>
  disch_then assume_tac >>
  `bind_outputs tf.lf_inst.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state tf.lf_state t)) = SOME t'` by
    (qpat_x_assum `bind_outputs _ _ (merge_callee_state tf.lf_state t) = SOME t'` mp_tac >>
     simp[adopt_return_fmp_def]) >>
  qpat_x_assum `!t_end t' suspended' ret' n lo gstk. _` (fn th =>
    qpat_assum `bind_outputs _ _ (adopt_return_fmp ret _) = SOME t'`
      (mp_then (Pat `bind_outputs _ _ _ = SOME _`) mp_tac th)) >>
  disch_then (qspecl_then [`TL suspended`, `ta.vs_alloca_next`, `lo`, `gtail`] mp_tac) >>
  (impl_tac >- (pure_rewrite_tac [DROP_1] >>
     conj_tac >- first_assum ACCEPT_TAC >>
     rewrite_tac [] >>
     qpat_assum `!q. q < LENGTH (sf::astail) ==> ?f. lo <= f /\ _`
       (qspec_then `0` mp_tac) >> simp_tac (srw_ss()) [] >>
     strip_tac >> conj_tac >- metis_tac[arithmeticTheory.LESS_EQ_TRANS] >>
     Cases_on `suspended` >> simp[])) >> strip_tac >>
  conj_tac
  >- (qpat_x_assum `ld_alloc_account sk _ _ s' t'` mp_tac >>
      Cases_on `suspended` >> simp[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (map_every qx_gen_tac [`owner`, `bx`, `sx`] >> disch_tac >> conj_tac
      >- (simp[Abbr `owners`] >> metis_tac[]) >>
      `ld_live (sf::astail) L AP AG (owner,bx,sx)` by
        (qpat_x_assum `ld_live astail _ _ _ (owner,bx,sx)` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >>
         simp[lowerDloadOwnershipTheory.ld_live_def,
              lowerDloadOwnershipTheory.ld_selected_def,
              finite_mapTheory.FLOOKUP_DRESTRICT] >> metis_tac[]) >>
      qpat_x_assum `!owner bs sz. ld_live (sf::astail) _ _ _ _ ==> _` drule >> simp[]) >>
  `LIST_REL (\f g. ?V keys d A. ld_saved_embedded V E keys d A f g)
     astail gtail` by
    (simp[LIST_REL_EL_EQN] >> conj_tac >- fs[] >>
     qx_gen_tac `q` >> strip_tac >>
     qpat_assum `!q. q < LENGTH (sf::astail) ==> ld_saved_embedded _ _ _ _ _ _ _ /\ _`
       (qspec_then `SUC q` mp_tac) >> simp_tac (srw_ss()) [] >>
     (impl_tac >- first_assum ACCEPT_TAC) >>
     strip_tac >> goal_assum (drule_at Any)) >>
  `LIST_REL (\f g. ?V keys d A. ld_saved_embedded V (DRESTRICT E owners) keys d A f g)
     astail gtail` by
    (irule lowerDloadReturnRestoreTheory.ld_return_stack_table >>
     goal_assum (drule_at Any) >>
     qexistsl [`COMPL (set sf.lf_inst.inst_outputs)`, `sf`] >>
     simp[Abbr `owners`]) >>
  conj_tac
  >- (map_every qx_gen_tac [`owner`, `bx`, `tx`, `sx`] >> strip_tac >>
      `owner IN live` by metis_tac[SUBSET_DEF] >>
      `ld_site_entry E owner bx tx sx` by
        fs[lowerDloadLifetimeTheory.ld_site_entry_restrict] >>
      qpat_assum `!owner bs bt sz. _ ==> _ /\ _ /\ _ < _ /\ _ < _`
        drule_all >> strip_tac >>
      conj_tac >- first_assum ACCEPT_TAC >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `ld_frame_data _ _ (DRESTRICT E owners) _ _ _ _ _ _ _ _ _ _`
        (strip_assume_tac o REWRITE_RULE [lowerDloadCoverageInvariantTheory.ld_frame_data_def]) >>
      `?bx' sx'. ld_live astail sf.lf_local sf.lf_params
         (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))) (owner,bx',sx')` by
        (qpat_x_assum `owner IN owners` mp_tac >>
         simp[Abbr `owners`]) >>
      `?tx'. ld_site_entry (DRESTRICT E owners) owner bx' tx' sx'` by
        (irule lowerDloadReturnRestoreTheory.ld_live_source_entry >>
         goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
         goal_assum (drule_at Any) >> metis_tac[]) >>
      `bx' = bx /\ sx' = sx` by
        (fs[lowerDloadLifetimeTheory.ld_site_entry_def] >> metis_tac[]) >>
      qpat_x_assum `bx' = bx` SUBST_ALL_TAC >>
      qpat_x_assum `sx' = sx` SUBST_ALL_TAC >>
      conj_tac
      >- (qpat_assum `ld_annotated_reachable vs0 CS astail k _ _ _ _ _ next _`
            (mp_then (Pat `ld_annotated_reachable _ _ _ _ _ _ _ _ _ _ _`) mp_tac
              lowerDloadOwnershipTheory.ld_annotated_live_endpoint) >>
          disch_then drule >> simp[]) >>
      irule lowerDloadTargetGeometryTheory.ld_paired_live_endpoints >>
      goal_assum (drule_at Any) >> goal_assum (drule_at Any) >>
      goal_assum (drule_at Any) >> metis_tac[]) >>
  conj_tac
  >- (map_every qx_gen_tac [`owner`, `bx`, `tx`, `sx`] >> strip_tac >>
      `?bx' sx'. ld_live astail sf.lf_local sf.lf_params
         (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))) (owner,bx',sx')` by
        (qpat_x_assum `owner IN owners` mp_tac >> simp[Abbr `owners`]) >>
      `ld_site_entry E owner bx tx sx` by
        fs[lowerDloadLifetimeTheory.ld_site_entry_restrict] >>
      `bx'=bx /\ sx'=sx` by
        (qpat_assum `ld_frame_data _ _ (DRESTRICT E owners) _ _ _ _ _ _ _ _ _ _`
          (strip_assume_tac o REWRITE_RULE [lowerDloadCoverageInvariantTheory.ld_frame_data_def]) >>
         drule_all lowerDloadReturnRestoreTheory.ld_live_source_entry >> strip_tac >>
         fs[lowerDloadLifetimeTheory.ld_site_entry_def] >> metis_tac[]) >>
      qpat_x_assum `bx' = bx` SUBST_ALL_TAC >>
      qpat_x_assum `sx' = sx` SUBST_ALL_TAC >>
      qpat_x_assum `!owner bs bt sz. ld_live astail _ _ _ _ /\ _ ==> _` drule_all >> simp[]) >>
  conj_tac
  >- (simp[ptrDisciplineTheory.op_taint_def, FLOOKUP_DRESTRICT] >>
      rpt strip_tac >> Cases_on `MEM v sf.lf_inst.inst_outputs` >> simp[] >>
      qpat_x_assum `!v. (case FLOOKUP sf.lf_tvar v of NONE => _ | SOME m => _) SUBSET _`
        (qspec_then `v` ACCEPT_TAC)) >>
  conj_tac
  >- (simp[ptrDisciplineTheory.op_taint_def, FLOOKUP_DRESTRICT] >>
      rpt strip_tac >> Cases_on `MEM v sf.lf_inst.inst_outputs` >> simp[] >>
      qpat_x_assum `!v. (case FLOOKUP tf.lf_tvar v of NONE => _ | SOME m => _) SUBSET _`
        (qspec_then `v` ACCEPT_TAC)) >>
  conj_tac >- fs[] >> conj_tac >- fs[] >> conj_tac >- fs[] >>
  conj_tac
  >- (irule lowerDloadReturnRestoreTheory.ld_return_parameter_envelope >>
      conj_tac >- (qexistsl [`astail`, `COMPL (set sf.lf_inst.inst_outputs)`] >>
                    simp[Abbr `owners`]) >>
      goal_assum (drule_at Any) >>
      conj_tac
      >- (qexistsl [`s`, `sf.lf_inst.inst_outputs`, `ret.iret_values`] >>
          qpat_assum `bind_outputs _ _ (adopt_return_fmp ret _) = SOME s'` mp_tac >>
          simp[adopt_return_fmp_def]) >>
      qexistsl [`t`, `tf.lf_inst.inst_outputs`, `ret.iret_values`] >>
      qpat_assum `bind_outputs _ _ (adopt_return_fmp ret _) = SOME t'` mp_tac >>
      simp[adopt_return_fmp_def]) >>
  drule ld_normal_data_companions >> strip_tac >>
  irule lowerDloadReturnRestoreTheory.ld_return_global_companions >>
  qexistsl [`sf.lf_state`, `tf.lf_state`, `s`, `t`,
            `sf.lf_inst.inst_outputs`, `tf.lf_inst.inst_outputs`,
            `ret.iret_values`, `ret.iret_values`] >>
  asm_rewrite_tac [] >>
  drule_all lowerDloadReturnRestoreTheory.ld_annotated_return_call_ctx >> simp[]
QED

Finalise ld_recursive_return_normal_prefix_static

Theorem ld_recursive_return_normal_prefix:
  ^ld_return_normal_prefix
Proof
  mp_tac ld_recursive_return_normal_prefix_static >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt (ho_match_mp_tac MONO_ALL >> gen_tac) >>
  disch_tac >> disch_tac >> first_x_assum irule >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_normal_data_inst_idx:
  !CS fn V U lo E L H AP BP AG BH tn un sx tx n m astk live keys d A suspended gstk f.
    ld_normal_data CS fn V U lo E L H AP BP AG BH tn un
      (sx with vs_inst_idx := n) (tx with vs_inst_idx := m)
      astk live keys d A suspended gstk f =
    ld_normal_data CS fn V U lo E L H AP BP AG BH tn un
      sx tx astk live keys d A suspended gstk f
Proof
  simp[NoAsms, ld_normal_data_def,
    lowerDloadCoverageInvariantTheory.ld_frame_data_def,
    lowerDloadFrameCertificateTheory.ld_frame_embedding_def,
    lowerDloadSharedStateTheory.ld_shared_state_def,
    lowerDloadPairedBoundaryTheory.ld_owned_vars_def,
    venomStateTheory.lookup_var_def,
    lowerDloadAllocationTheory.ld_alloc_account_def, allocas_from_def,
    venomStateTheory.read_memory_def, ptrDisciplineTheory.dyn_floor_def]
QED

Theorem ld_recursive_return_restore_static:
  ^(rhs (concl (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)
    (subst [``o1_run_state_ok`` |-> ld_static_run] ld_proposed_combined_return_restore))))
Proof
  rpt gen_tac >> disch_tac >>
  first_assum (mp_tac o MATCH_MP ld_recursive_return_normal_prefix_static) >>
  simp_tac bool_ss [LET_THM] >> CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_then (qx_choose_then `floor` strip_assume_tac) >>
  qexists_tac `floor` >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `_ /\ _` mp_tac >> strip_tac >>
  TRY (qpat_x_assum `0 < n` mp_tac >> simp[] >> NO_TAC) >>
  qpat_x_assum `astk = sf::astail` SUBST_ALL_TAC >>
  qpat_x_assum `gstk = tf::gtail` SUBST_ALL_TAC >>
  qpat_assum `!q. q < LENGTH (sf::astail) ==> ld_saved_embedded _ _ _ _ _ _ _ /\ _`
    (qspec_then `0` mp_tac) >>
  simp_tac (srw_ss()) [LENGTH, prim_recTheory.LESS_0, EL, DROP, HD, TL] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `?sk' stn. _`
    (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `wf_function sf.lf_fn` by
    (qpat_x_assum `o1_ctx_shape CS` mp_tac >>
     simp[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM] >> rpt strip_tac >>
     qpat_x_assum `!e. _ ==> o1_fn_shape CS e`
       (qspec_then `sf.lf_fn` mp_tac) >>
     simp[o1PassContractTheory.o1_fn_shape_def]) >>
  `active_inst sf.lf_fn sf.lf_inst sf.lf_state` by
    (irule lowerDloadProvenanceSupportTheory.ld_annotated_active_inst >>
     goal_assum (drule_at Any)) >>
  `?next. active_inst sf.lf_fn next
    (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)` by
    (irule o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_successor >>
     conj_tac >- asm_rewrite_tac [] >>
     qexistsl [`sf.lf_inst`, `ret`, `s`] >> simp[adopt_return_fmp_def]) >>
  qpat_assum `bind_outputs sf.lf_inst.inst_outputs _ _ = SOME s'`
    (strip_assume_tac o MATCH_MP o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_control) >>
  qpat_assum `bind_outputs tf.lf_inst.inst_outputs _ _ = SOME t'`
    (strip_assume_tac o MATCH_MP o1LowerDloadRunnerBoundaryTheory.ld_invoke_bind_control) >>
  `post' <> []` by
    (strip_tac >>
     qpat_x_assum `active_inst sf.lf_fn next _`
       (strip_assume_tac o REWRITE_RULE [active_inst_def]) >>
     `ALL_DISTINCT (MAP (\bb. bb.bb_label) sf.lf_fn.fn_blocks)` by
       (qpat_assum `wf_function sf.lf_fn` mp_tac >>
        simp_tac bool_ss [wf_function_def, fn_labels_def] >>
        metis_tac[]) >>
     `lookup_block sf.lf_state.vs_current_bb sf.lf_fn.fn_blocks = SOME bb'` by
       (irule MEM_lookup_block >> simp[]) >>
     `bb' = bs` by metis_tac[optionTheory.SOME_11] >>
     qpat_x_assum `bb' = bs` SUBST_ALL_TAC >>
     qpat_x_assum `_ < LENGTH bs.bb_instructions` mp_tac >>
     simp[]) >>
  Cases_on `post'` >- fs[] >>
  rename1 `bs.bb_instructions = pre' ++ [sf.lf_inst] ++ ni::rest` >>
  Cases_on `lower_dload_inst_supply d ni` >>
  rename1 `lower_dload_inst_supply d ni = (nextcode,nd)` >>
  Cases_on `lower_dload_insts_supply nd rest` >>
  rename1 `lower_dload_insts_supply nd rest = (nexttail,nb)` >>
  `tail' = nextcode ++ nexttail /\ nb = b` by
    (qpat_x_assum `lower_dload_insts_supply d (ni::rest) = _` mp_tac >>
     simp[lower_dload_insts_supply_def]) >>
  `nextcode <> []` by
    (irule o1ContractLowerDloadTheory.lower_dload_inst_supply_nonempty >>
     goal_assum (drule_at Any)) >>
  `active_inst tf.lf_fn (HD nextcode)
     (t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx)` by
    (rewrite_tac[active_inst_def] >> qexists_tac `bt` >>
     `MEM bt tf.lf_fn.fn_blocks /\ bt.bb_label = tf.lf_state.vs_current_bb` by
       (conj_tac
        >- (irule lookup_block_MEM >> goal_assum (drule_at Any)) >>
        irule lookup_block_label >> goal_assum (drule_at Any)) >>
     simp[EL_APPEND2] >>
     Cases_on `nextcode`
     >- (qpat_x_assum `[] <> []` mp_tac >> simp[]) >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[NoAsms, EL_APPEND2]) >>
  conj_tac >- (qexists_tac `HD nextcode` >> first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >>
  conj_tac
  >- (qpat_x_assum `alloca_inv t'` mp_tac >>
      simp[venomMemDefsTheory.alloca_inv_def,
           venomMemDefsTheory.allocas_non_overlapping_def,
           venomMemDefsTheory.alloca_next_valid_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      qpat_x_assum `!f i st tv. MEM (f,i,st,tv) projected_stk ==> _` irule >>
      simp[] >> qexistsl_tac [`f'`, `i'`, `tv`] >>
      disj2_tac >> first_assum ACCEPT_TAC) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) tf.lf_fn.fn_blocks)` by
    (qpat_assum `lower_dload_function_supply sa sf.lf_fn = _`
       (strip_assume_tac o MATCH_MP
          o1ContractLowerDloadTheory.lower_dload_function_supply_labels) >>
     qpat_assum `wf_function sf.lf_fn` mp_tac >>
     simp_tac bool_ss [wf_function_def] >> strip_tac >>
     fs[GSYM fn_labels_def]) >>
  `lookup_block (t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx).vs_current_bb
       tf.lf_fn.fn_blocks = SOME bt` by
    (simp_tac (srw_ss()) [] >>
     qpat_assum `t'.vs_current_bb = _` (fn th => rewrite_tac [th]) >>
     first_assum ACCEPT_TAC) >>
  `j' = HD nextcode` by
    (qpat_assum `active_inst tf.lf_fn j' _`
       (mp_then Any mp_tac ld_active_lookup_el) >>
     simp[] >> Cases_on `nextcode`
     >- (qpat_x_assum `[] <> []` mp_tac >> REWRITE_TAC []) >>
     pure_rewrite_tac[GSYM APPEND_ASSOC] >> simp[NoAsms, EL_APPEND2]) >>
  `active_inst sf.lf_fn ni (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)` by
    (rewrite_tac[active_inst_def] >> qexists_tac `bs` >>
     conj_tac >- (irule lookup_block_MEM >> goal_assum (drule_at Any)) >>
     `bs.bb_label = sf.lf_state.vs_current_bb` by
       (irule lookup_block_label >> goal_assum (drule_at Any)) >>
     simp[EL_APPEND2] >> simp[NoAsms, arithmeticTheory.ADD1]) >>
  `lower_dload_insts_supply a (pre' ++ [sf.lf_inst]) =
       (p' ++ [tf.lf_inst],d)` by
    (irule lowerDloadSupplySegmentTheory.lower_dload_insts_supply_append_forward >>
     goal_assum (drule_at Any) >> simp[lower_dload_insts_supply_def]) >>
  Cases_on `in_revert_forward sf.lf_fn
    (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)`
  >- suspend "revert_successor" >>
  disj1_tac >>
  qexistsl_tac [`astail`, `gtail`, `k`, `sf.lf_local`, `sf.lf_params`,
    `DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))`,
    `tn with t_var := DRESTRICT sf.lf_tvar (COMPL (set sf.lf_inst.inst_outputs))`,
    `sf.lf_fn`, `ni`, `s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx`,
    `t' with vs_inst_idx := SUC tf.lf_state.vs_inst_idx`,
    `un with t_var := DRESTRICT tf.lf_tvar (COMPL (set tf.lf_inst.inst_outputs))`,
    `DRESTRICT E {owner | ?bs sz. ld_live astail sf.lf_local sf.lf_params
      (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))) (owner,bs,sz)}`,
    `tf.lf_local`, `tf.lf_params`,
    `DRESTRICT tf.lf_prov (COMPL (set tf.lf_inst.inst_outputs))`,
    `{owner | ?bs sz. ld_live astail sf.lf_local sf.lf_params
      (DRESTRICT sf.lf_prov (COMPL (set sf.lf_inst.inst_outputs))) (owner,bs,sz)}`,
    `HD suspended`, `TL suspended`, `floor`, `sa`, `sb`, `bs`, `bt`,
    `a`, `d`, `nd`, `b`, `pre' ++ [sf.lf_inst]`, `rest`,
    `p' ++ [tf.lf_inst]`, `nextcode`, `nexttail`, `bpre'`, `bpost'`, `gp`, `gt`,
    `TL supports`, `TL savedkeys`, `origin`, `0`] >>
  `ptr_discipline lo CS vs0` by
    (qpat_assum `lo = vs0.vs_alloca_next` SUBST1_TAC >>
     RULE_L_ASSUM_TAC (CONJUNCTS o BETA_RULE) >>
     drule_all lowerDloadReachableFloorTheory.ld_o1_src_inv_frontier_discipline_static >>
     disch_then ACCEPT_TAC) >>
  `lookup_block s'.vs_current_bb sf.lf_fn.fn_blocks = SOME bs` by
    (qpat_assum `s'.vs_current_bb = sf.lf_state.vs_current_bb` SUBST1_TAC >>
     first_assum ACCEPT_TAC) >>
  `bs.bb_instructions = pre' ++ sf.lf_inst::ni::rest` by
    asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
  `~(pure_decode_opcode sf.lf_inst.inst_opcode \/
     MEM sf.lf_inst.inst_opcode [MLOAD; ILOAD; SHA3; ASSERT; NOP])` by
    simp[decodeAbortDefsTheory.pure_decode_opcode_def,
         decodeAbortDefsTheory.operand_only_opcode_def] >>
  qpat_assum `!inst'. active_inst sf.lf_fn inst' _ ==> _`
    (qspec_then `ni` (fn th => assume_tac (MP th
      (ASSUME ``active_inst sf.lf_fn ni
        (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx)``)))) >>
  drule_all ld_source_history_after_next >> disch_tac >>
  conj_tac
  >- (qpat_x_assum `!inst'. active_inst sf.lf_fn inst' _ ==> _` irule >>
      first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- suspend "normal_data_position" >>
  conj_tac
  >- (qexistsl_tac [`cpre'`, `cpost'`, `gpre'`, `gpost'`, `observed'`, `out'`] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  ntac 6 (conj_tac >- first_assum ACCEPT_TAC) >>
  conj_tac >- (asm_rewrite_tac[] >> simp_tac (srw_ss()) [GSYM APPEND_ASSOC]) >>
  ntac 3 (conj_tac >- asm_rewrite_tac[]) >>
  conj_tac >- (asm_rewrite_tac[] >> simp_tac (srw_ss()) [GSYM APPEND_ASSOC]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (simp_tac (srw_ss()) [] >>
      qpat_assum `s'.vs_current_bb = _` (fn th => rewrite_tac[th]) >>
      first_assum ACCEPT_TAC) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  ntac 7 (conj_tac >- simp[]) >>
  conj_tac >- simp[] >>
  conj_tac >- suspend "tail_caps" >>
  conj_tac >- fs[] >>
  conj_tac >- (qpat_x_assum `LENGTH supports = _` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> simp[LENGTH_TL]) >>
  conj_tac >- (qpat_x_assum `LENGTH savedkeys = _` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> simp[LENGTH_TL]) >>
  conj_tac >- (qpat_x_assum `LENGTH suspended = _` mp_tac >>
               POP_ASSUM_LIST (K ALL_TAC) >> simp[LENGTH_TL]) >>
  conj_tac >- suspend "tail_saved" >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (qpat_x_assum `alloca_inv t'` mp_tac >>
      simp[venomMemDefsTheory.alloca_inv_def,
           venomMemDefsTheory.allocas_non_overlapping_def,
           venomMemDefsTheory.alloca_next_valid_def]) >>
  qpat_x_assum `?stk PG G. frame_reachable_while _ _ _ _ _ _ _ _ _ _ /\ _`
    (ACCEPT_TAC o SIMP_RULE (srw_ss()) [])
QED

Resume ld_recursive_return_restore_static[normal_data_position]:
  rewrite_tac[ld_normal_data_inst_idx] >>
  qpat_x_assum `ld_normal_data CS sf.lf_fn _ _ _ _ _ _ _ _ _ _ _ _ s' t' _ _ _ _ _ _ _ _`
    mp_tac >>
  qpat_x_assum `HD supports = _` mp_tac >>
  qpat_x_assum `HD savedkeys = _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >> simp[]
QED

Resume ld_recursive_return_restore_static[tail_caps]:
  qpat_x_assum `LIST_REL _ (A::suspended) _` mp_tac >>
  qpat_x_assum `LENGTH suspended = _` mp_tac >>
  POP_ASSUM_LIST (K ALL_TAC) >>
  Cases_on `suspended` >> simp[]
QED

Resume ld_recursive_return_restore_static[tail_saved]:
  gen_tac >> disch_tac >>
  qpat_x_assum `!q. q < LENGTH (sf::astail) ==> ld_saved_embedded _ _ _ _ _ _ _ /\ _`
    (qspec_then `SUC q` mp_tac) >>
  simp_tac std_ss [LENGTH, prim_recTheory.LESS_MONO_EQ, EL, HD, TL, prim_recTheory.PRE, DROP] >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `DROP (SUC (SUC q)) suspended = DROP (SUC q) (TL suspended)` by
    (Cases_on `suspended` >> simp[DROP]) >>
  conj_tac
  >- (irule ld_return_tail_table >>
      conj_tac
      >- (qexistsl [`astail`, `COMPL (set sf.lf_inst.inst_outputs)`, `sf`] >>
          simp[] >> metis_tac[EL_MEM]) >>
      qpat_x_assum `ld_saved_embedded _ E _ _ _ _ _` mp_tac >>
      qpat_x_assum `DROP (SUC (SUC q)) suspended = _` mp_tac >>
      POP_ASSUM_LIST (K ALL_TAC) >> simp[]) >>
  ntac 4 (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `?sk stn origin sa sb cpre cpost gpre gpost observed out bs bt bpre bpost gp gt a b pre post p tail c d. _`
    mp_tac >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  pure_rewrite_tac [GSYM APPEND_ASSOC, APPEND] >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_x_assum `(_ /\ _ /\ _ /\ entry_fn_no_params _) \/ _` mp_tac >>
  (disch_then DISJ_CASES_TAC)
  >- (disj1_tac >> first_assum ACCEPT_TAC) >>
  disj2_tac >>
  pop_assum (map_every assume_tac o CONJUNCTS) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  gen_tac >> disch_tac >> irule ld_return_parameter_values >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  ntac 2 (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`astail`,`COMPL (set sf.lf_inst.inst_outputs)`,`sf`] >>
  conj_tac >- REFL_TAC >> disj2_tac >>
  qexists_tac `EL q astail` >> simp[EL_MEM]
QED

Resume ld_recursive_return_restore_static[revert_successor]:
  `lower_dload_insts_supply a
     (TAKE (s' with vs_inst_idx := SUC sf.lf_state.vs_inst_idx).vs_inst_idx
       bs.bb_instructions) = (p' ++ [tf.lf_inst],d)` by
    (`TAKE (SUC sf.lf_state.vs_inst_idx) bs.bb_instructions =
       pre' ++ [sf.lf_inst]` by
       (asm_rewrite_tac[] >>
        simp[TAKE_APPEND, TAKE_LENGTH_TOO_LONG, arithmeticTheory.ADD1]) >>
     simp_tac (srw_ss()) [] >>
     pop_assum (fn th => rewrite_tac[th]) >> first_assum ACCEPT_TAC) >>
  `get_instruction bt (SUC tf.lf_state.vs_inst_idx) = SOME j'` by
    (qpat_x_assum `bt.bb_instructions = _` mp_tac >>
     qpat_x_assum `tf.lf_state.vs_inst_idx = LENGTH p'` mp_tac >>
     qpat_x_assum `tail' = nextcode ++ nexttail` mp_tac >>
     qpat_x_assum `j' = HD nextcode` mp_tac >>
     qpat_x_assum `nextcode <> []` mp_tac >>
     POP_ASSUM_LIST (K all_tac) >> rpt strip_tac >>
     Cases_on `nextcode` >> gvs[get_instruction_def, EL_APPEND_EQN]) >>
  qpat_assum `in_revert_forward sf.lf_fn _`
    (mp_then Any mp_tac ld_recursive_configured_revert_exceptional) >>
  disch_then (fn th =>
    qpat_assum `fn_pass_step _ _ observed' sa sf.lf_fn out'`
      (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `lower_dload_block_supply a bs = (bt,b)`
      (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `lower_dload_blocks_supply sa bpre' = (gp,a)`
      (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `lower_dload_insts_supply a (TAKE _ _) = _`
      (mp_then Any mp_tac th)) >>
  disch_then (fn th =>
    qpat_assum `lookup_block (t' with vs_inst_idx := _).vs_current_bb _ = _`
      (mp_then (Pat `lookup_block t.vs_current_bb gn.fn_blocks = SOME gb`) mp_tac th)) >>
  disch_then (qspecl_then [`vs0`,`un`,`[]`,`j'`,`bpost'`,`CT`] mp_tac) >>
  (impl_tac >-
    (conj_tac >- asm_rewrite_tac[GSYM APPEND_ASSOC, APPEND] >>
     conj_tac >-
       (simp_tac (srw_ss()) [] >>
        qpat_assum `s'.vs_current_bb = _` (fn th => rewrite_tac[th]) >>
        first_assum ACCEPT_TAC) >>
     conj_tac >-
       (simp_tac (srw_ss()) [LENGTH_APPEND, LENGTH, arithmeticTheory.ADD1] >>
        qpat_assum `tf.lf_state.vs_inst_idx = LENGTH p'`
          (fn th => rewrite_tac[th])) >>
     simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC)) >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  disch_then (strip_assume_tac o SIMP_RULE (srw_ss()) []) >>
  disj2_tac >> disj1_tac >> qexistsl [`gb'`,`copypos`,`endpos`] >>
  simp_tac (srw_ss()) [] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise ld_recursive_return_restore_static

Theorem ld_recursive_return_restore:
  ^ld_proposed_combined_return_restore
Proof
  CONV_TAC (DEPTH_CONV (REWR_CONV LET_THM THENC BETA_CONV)) >>
  mp_tac ld_recursive_return_restore_static >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  rpt (ho_match_mp_tac MONO_ALL >> gen_tac) >>
  disch_tac >> disch_tac >> first_x_assum irule >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  first_x_assum (map_every assume_tac o CONJUNCTS) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Fixed-environment specialization of the provenance-forgetting induction.
   Unlike the raw five clause quotations, these premises quantify neither
   initial state nor context. No constructor closure is assumed implicitly. *)
Theorem ld_frame_reachable_fixed_projected_ind:
  !P.
  (!name fn lbl inst s1.
    CT.ctx_entry = SOME name /\
    lookup_function name CT.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    enters_block fn (vs0 with <|vs_prev_bb := NONE; vs_current_bb := lbl;
      vs_inst_idx := 0|>) s1 /\ active_inst fn inst s1 ==>
    P [] entry_taint fn inst s1) /\
  (!stk tn fn inst inst' s s' fuel.
    P stk tn fn inst s /\ active_inst fn inst s /\
    ~is_terminator inst.inst_opcode /\ inst.inst_opcode <> INVOKE /\
    step_inst fuel CT inst s = OK s' /\
    active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
    P stk (step_taint inst s s' tn) fn inst'
      (s' with vs_inst_idx := SUC s.vs_inst_idx)) /\
  (!stk tn fn inst inst' s s' s1 fuel.
    P stk tn fn inst s /\ active_inst fn inst s /\
    is_terminator inst.inst_opcode /\ step_inst fuel CT inst s = OK s' /\
    ~s'.vs_halted /\ enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
    P stk (entry_taint_vars fn s' tn) fn inst' s1) /\
  (!stk tn caller inv s nm ops callee args cs s1 inst.
    P stk tn caller inv s /\ active_inst caller inv s /\
    inv.inst_opcode = INVOKE /\ decode_invoke inv = SOME (nm,ops) /\
    lookup_function nm CT.ctx_functions = SOME callee /\
    eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs /\
    enters_block callee cs s1 /\ active_inst callee inst s1 ==>
    P ((caller,inv,s,tn.t_var)::stk) (tn with t_var := FEMPTY) callee inst s1) /\
  (!caller inv saved T stk tn fn rinst s ret s_end s' inst' fuel.
    P ((caller,inv,saved,T)::stk) tn fn rinst s /\ active_inst fn rinst s /\
    step_inst fuel CT rinst s = IntRet ret s_end /\
    bind_outputs inv.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state saved s_end)) = SOME s' /\
    active_inst caller inst' (s' with vs_inst_idx := SUC saved.vs_inst_idx) ==>
    P stk (tn with t_var := DRESTRICT T (COMPL (set inv.inst_outputs)))
      caller inst' (s' with vs_inst_idx := SUC saved.vs_inst_idx)) ==>
  !stk PG G tn fn inst s.
    frame_reachable vs0 CT stk PG G tn fn inst s ==>
    P (MAP (\f. (f.cf_fn,f.cf_inst,f.cf_state,f.cf_tvar)) stk) tn fn inst s
Proof
  gen_tac >> strip_tac >>
  qspec_then `\v c stk tn fn inst s.
    v = vs0 /\ c = CT ==> P stk tn fn inst s`
    mp_tac ld_frame_reachable_projected_ind >>
  (impl_tac >- (simp[] >> rpt conj_tac >> rpt gen_tac >>
    strip_tac >> gvs[] >> metis_tac[])) >>
  simp[]
QED

fun ld_fix_combined_environment clause =
  let val (v0::ct::rest,b) = strip_forall clause
  in subst [v0 |-> mk_var("vs0",type_of v0),
            ct |-> mk_var("CT",type_of ct)] (list_mk_forall(rest,b)) end;
val ld_recursive_combined_fixed_clauses =
  list_mk_conj (map ld_fix_combined_environment ld_recursive_combined_clause_goals);

Theorem ld_recursive_combined_coverage_conditional:
  ^ld_recursive_combined_fixed_clauses ==>
  !stk PG G un gn j t.
    frame_reachable vs0 CT stk PG G un gn j t ==>
    (^ld_recursive_combined_candidate) vs0 CT
      (MAP (\f. (f.cf_fn,f.cf_inst,f.cf_state,f.cf_tvar)) stk) un gn j t
Proof
  qspec_then `\stk un gn j t.
    (^ld_recursive_combined_candidate) vs0 CT stk un gn j t`
    mp_tac ld_frame_reachable_fixed_projected_ind >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >> disch_then ACCEPT_TAC
QED

(* Exact syntactic complement of the ordinary producer for successful NEXT.
   This is an opcode audit only, not a semantic closure producer. *)
val ld_audited_ordinary_opcodes =
  let val (_,b) = dest_forall (concl ld_normal_ordinary_next_backward)
      val (pre,_) = dest_imp b
      val ordinary = hd (filter
        (can (match_term ``MEM (ii:instruction).inst_opcode ops``))
        (strip_conj pre))
  in find_term listSyntax.is_list ordinary end;

Theorem ld_recursive_next_opcode_partition:
  ~is_terminator opc /\ opc <> INVOKE ==>
  (MEM opc ^ld_audited_ordinary_opcodes <=>
   ~MEM opc [ALLOCA; DLOAD; DLOADBYTES; CALL; STATICCALL; DELEGATECALL;
             CREATE; CREATE2; MEMTOP; FMP_PARAM; PHI; GETFMP; SETFMP])
Proof
  Cases_on `opc` >> simp[is_terminator_def]
QED

(* GLOBAL CONSTRUCTOR AUDIT -- supersedes the unfinished constructor ledger
   above, but does not alter any accepted result or assert global coverage.

   CHECKED ASSEMBLY INTERFACE:
   ld_frame_reachable_fixed_projected_ind fixes vs0 and CT before requiring
   the five clauses. ld_recursive_combined_coverage_conditional substitutes
   the CURRENT combined quotation, with no candidate unfolding in its proof.
   Its antecedent is exactly the conjunction of ENTRY, NEXT, BLOCK, CALL,
   RETURN generated at those fixed environments; its conclusion is combined
   coverage of every frame_reachable vs0 CT state at the projected actual
   target stack. In particular the quotation names for clauses are not proofs
   and no arbitrary-context induction premise is silently specialized.

   EXISTING CONSTRUCTOR MAPPING:
   ENTRY: ld_recursive_combined_entry_clause.
   BLOCK: ld_recursive_combined_block_clause.
   CALL: ld_recursive_combined_call_clause.
   RETURN: ld_recursive_return_restore (accepted E0499), including normal and
     exceptional restored callers. Its conclusion universally supplies the
     combined candidate at every actual resumed active j'. It consumes the
     paired-pop inputs of ld_recursive_paired_return_pop, so the remaining
     rule-5 specialization must chain that existing prefix/pop interface,
     not assume a completed source run. Do not reopen restoration itself.
   ENTRY/BLOCK/CALL use the frozen environmental antecedent and
   lo=vs0.vs_alloca_next. RETURN needs the described prefix/pop specialization;
   NEXT is not yet a full constructor theorem.

   NEXT PARTITION:
   First split the candidate's exceptional interval from its normal witness.
   In the normal witness, n+1 < LENGTH code is the strict-progress restriction
   ld_recursive_combined_inside, closed by ld_recursive_combined_prefix_next.
   This includes the FIRST macro step at n=0; inside is not merely n>0.
   At the last step n+1=LENGTH code, DLOAD has four instructions and n=3,
   DLOADBYTES has two and n=1. Use ld_recursive_combined_load_next and
   ld_recursive_combined_bytes_next respectively. All other instructions
   have singleton code and n=0: use ld_recursive_combined_alloca_next for
   ALLOCA, or ld_recursive_combined_ordinary_next on its exact opcode list.
   Each restriction retains the same saved witnesses, rather than recovering
   strengthened geometry from a forgetting theorem. The configured segment
   equations and active position in the candidate supply this split; the
   unrestricted dispatcher implementing the split is still unproved.

   ld_recursive_next_opcode_partition checks the exact remaining opcode list
   after excluding terminators and INVOKE. Its non-macro/nonordinary members
   are CALL, STATICCALL, DELEGATECALL, CREATE, CREATE2, MEMTOP, FMP_PARAM, PHI,
   DALLOCA, GETFMP, SETFMP. Of these:
   - MEMTOP and FMP_PARAM are EXCLUDED by source fn_ptr_ok_def (not by
     o1_ctx_shape or a conjectured raw_opcode_ok).
   - DALLOCA/GETFMP/SETFMP are excluded by fmp_free_ctx/no_raw_fmp_ops and
     is_raw_fmp_opcode_def. DRET/RETFMP are already terminators, and are also
     forbidden. INITIAL_FMP and BUMP are NOT raw-FMP opcodes; they are in the
     ordinary producer. RETPC_PARAM is ordinary, unlike FMP_PARAM.
   - PHI has step_inst = Error "phi outside prefix", not a successful NEXT.
   - The five EXTERNAL opcodes are genuine uncovered successful NEXT cases.
     Their semantic backward producers/combined packaging are NOT supplied
     by the ordinary list. No shape assumption in the frozen task excludes
     them. MEMTOP is therefore not a semantic residual; external calls are.

   EXCEPTIONAL NEXT:
   ld_recursive_geometry_exceptional_next currently returns the geometry
   candidate, not the combined candidate. However ld_refine_saved leaves
   the exceptional disjunct literally unchanged (checked by its ML guard),
   and ld_refine_geometry adds only current/saved alloca_inv and the normal
   anchor property. Thus exceptional arms of geometry and combined are the
   SAME; no saved slice has to be invented there. A combined wrapper/dispatcher
   must select this arm, retain the two outer geometry facts, and reuse the
   interval successor certificate. A geometry-to-combined implication for
   the normal disjunct is NOT available. At a normal phase-zero anchor in
   in_revert_forward, ordinary_next's ~in_revert_forward premise fails: enter
   the configured exceptional interval using the existing configured revert
   entry certificate, with combined packaging still to be checked. These are
   packaging/dispatch residuals, not new ordinary backward semantics.

   ENVIRONMENTAL PREMISE LEDGER:
   o1_src_inv_def supplies both mem_inv dload_offset_ok CS vs0 and
   mem_inv dload_headroom_ok CS vs0 directly. Ordinary and ALLOCA use the
   headroom one; bytes uses offset; load uses BOTH. No implication between
   these memory invariants is needed. o1_run_state_ok and o1_ctx_shape are
   literal frozen hypotheses, and callee_first names CS.ctx_functions is
   literal as well. opaque_use_ok fn follows from shape and source function
   membership; configured stage, segment, original support, current source
   annotation, prefix, account and saved geometry come from normal witnesses.
   Annotated erasure and mem_inv_raw_reachable specialize memory invariants
   at the source anchor. These are local premises, not target provenance.

   The common P in !g. MEM g CS.ctx_functions ==> fn_ptr_ok P g is available
   from ONE existential witness in ptr_discipline_def and EVERY_MEM; choose
   that witness once. It is not a separate P chosen independently per fn.
   o1_src_inv gives ?l. fixed_region_reserved l CS /\ ptr_discipline l CS vs0.
   Its ptr_discipline only implies l <= vs0.vs_alloca_next, NOT equality.
   The present full constructor interfaces fix lo=vs0.vs_alloca_next, and
   the normal NEXT interfaces require ptr_discipline at their same lo.
   Consequently raising that existential discipline to the fixed initial
   frontier remains an environmental transport residual: no such lemma has
   been identified or proved here. access_ok becomes weaker as its lo grows,
   but allocas_from becomes stronger, so substitution by arithmetic alone is
   invalid. Initial empty allocas and reachable allocation-frontier geometry
   may establish the missing transport; this audit does not assume it.

   OWNERSHIP FOR STRATEGY REVIEW:
   allocation.closure's local macro/account/geometry work is represented by
   the accepted combined ALLOCA/load/bytes/prefix producers; remaining work
   is their exhaustive NEXT dispatch and the common floor transport, not a
   duplicate allocation producer. external.closure still owns the five
   external NEXT cases and later external/request observations. return.close
   restoration is covered by ld_recursive_return_restore; no new RETURN
   producer is required. coverage.close owns unconditional five-clause
   assembly, including opcode exclusions, exceptional packaging and environment
   discharge. Terminal/Halt/dead-set consumers and frozen final taint assembly
   remain outside this diagnostic; conditional coverage proves none of them.
*)

Theorem ld_supply_external_singleton[local]:
  lower_dload_inst_supply a i = (code,b) /\ MEM j code /\
  MEM j.inst_opcode [CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2] ==>
  code = [i] /\ j = i
Proof
  Cases_on `i.inst_opcode = DLOAD`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[]) >>
  Cases_on `i.inst_opcode = DLOADBYTES`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[]) >>
  simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gvs[]
QED

Theorem ld_recursive_combined_request_observation:
  dead_wf D /\ taint_within D CS vs0 /\ ptr_discipline lo CS vs0 /\
  o1_ctx_shape CS /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t /\
  j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = OK t' /\
  LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
  un.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
    (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
  un.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
    (t.vs_transient t.vs_call_ctx.cc_address)
Proof
  strip_tac >>
  `~(^ld_recursive_decode_tail) gn j t` by
    (BETA_TAC >> strip_tac >>
     drule_all decodeStopReachTheory.decode_abort_prefix_step >> strip_tac >>
     qpat_x_assum `!fuel ctx t'. step_inst _ _ _ _ = OK _ ==> _` drule_all >>
     strip_tac >> gvs[]) >>
  drule_all ld_recursive_combined_saved_forget >>
  disch_then (mp_tac o MATCH_MP ld_recursive_saved_forget) >>
  qpat_x_assum `(^ld_recursive_combined_candidate) _ _ _ _ _ _ _` kall_tac >>
  BETA_TAC >> disch_then (DISJ_CASES_THEN2 mp_tac mp_tac)
  >- (strip_tac >> drule_all ld_request_growth_external >> disch_tac >>
      `MEM j code` by
        (FIRST [qpat_x_assum `j = HD code` SUBST1_TAC >>
                  Cases_on `code` >> fs[],
                qpat_x_assum `j = EL n code` SUBST1_TAC >>
                  irule EL_MEM >> simp[]]) >>
      drule_all ld_supply_external_singleton >> strip_tac >>
      TRY (qpat_x_assum `0 < n` mp_tac >>
           qpat_x_assum `n < LENGTH code` mp_tac >>
           qpat_x_assum `code = [i]` SUBST1_TAC >> simp[] >> NO_TAC) >>
      qpat_x_assum `!q. q < LENGTH astk ==> _` kall_tac >>
      `opaque_use_ok fn` by
        (qpat_assum `o1_ctx_shape CS` mp_tac >>
         qpat_assum `CS.ctx_functions = _` mp_tac >>
         POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
         fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
           o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
      `MEM i (fn_insts fn)` by
        (qpat_assum `active_inst fn i s` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
         simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
         metis_tac[EL_MEM]) >>
      `!v. MEM (Var v) i.inst_operands ==> MEM v (fn_ir_vars fn)` by
        metis_tac[ld_original_operand_support] >>
      qpat_x_assum `CS.ctx_functions = _` kall_tac >>
      qpat_x_assum `CT.ctx_functions = _` kall_tac >>
      `j = i` by simp[] >>
      qpat_x_assum `j = i` SUBST_ALL_TAC >>
      drule_at (Pat `ld_normal_data _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`)
        ld_normal_request_observation >>
      disch_then drule >>
      disch_then (drule_at (Pat `ld_stack_origin _ _ _ _ _`)) >>
      disch_then (drule_at (Pat `callee_first _ _`)) >>
      disch_then (drule_at (Pat `dead_wf _`)) >>
      disch_then (qspecl_then [`t'`, `fuel`, `P`, `CT`] mp_tac) >>
      simp_tac (srw_ss()) [listTheory.MAP_MAP_o, combinTheory.o_DEF, ld_erase_frame_def] >>
      qpat_x_assum `t = ta` SUBST_ALL_TAC >>
      qpat_x_assum `un = ua` SUBST_ALL_TAC >>
      impl_tac >- (
        rpt conj_tac >> FIRST [first_assum ACCEPT_TAC,
          qpat_x_assum `LIST_REL _ (A::suspended) _` mp_tac >>
            simp_tac (srw_ss()) [] >> NO_TAC,
          qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp_tac (srw_ss()) [] >> NO_TAC,
          qpat_x_assum `V = set (fn_ir_vars fn)` (fn th => rewrite_tac[th]) >>
            metis_tac[]]) >> simp[]) >>
  strip_tac >> drule_all ld_revert_interval_requests >> strip_tac >> gvs[]
QED

Triviality ld_recursive_combined_decode_next:
  alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  (^ld_recursive_decode_tail) gn j t /\ step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all ld_recursive_decode_tail_next >> disch_tac >>
  BETA_TAC >> conj_tac
  >- (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
      goal_assum (drule_at Any)) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  disj2_tac >> disj2_tac >> first_assum (ACCEPT_TAC o BETA_RULE)
QED

Theorem ld_recursive_combined_exceptional_next[local]:
  alloca_inv t /\ (!f i st tv. MEM (f,i,st,tv) stk ==> alloca_inv st) /\
  revert_forward_pair bb copypos endpos /\
  copypos <= t.vs_inst_idx /\ t.vs_inst_idx <= endpos /\
  get_instruction bb t.vs_inst_idx = SOME j /\
  lookup_block t.vs_current_bb gn.fn_blocks = SOME bb /\
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks) /\
  step_inst fuel CT j t = OK z /\
  active_inst gn j' (z with vs_inst_idx := SUC t.vs_inst_idx) ==>
  (^ld_recursive_combined_candidate) vs0 CT stk (step_taint j t z un) gn j'
    (z with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >>
  `alloca_inv (z with vs_inst_idx := SUC t.vs_inst_idx)` by
    (irule ld_step_next_alloca_inv >> goal_assum (drule_at Any) >>
     goal_assum (drule_at Any)) >>
  qspec_then `\s. F` mp_tac ld_recursive_exceptional_next_anchor >>
  (impl_tac >- asm_rewrite_tac[]) >>
  BETA_TAC >> simp_tac (srw_ss()) [] >> disch_tac >>
  BETA_TAC >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

(* Phase selection keeps the complete normal witness body opaque until the
   numeric bound is isolated. No saved certificate is reconstructed. *)
val (ld_recursive_combined_phase_choice,ld_recursive_combined_complete,
     ld_recursive_combined_exceptional,ld_combined_phase_binders) =
  let
    val (args,body) = strip_abs ld_recursive_combined_candidate
    val [current,saved,alternatives] = strip_conj body
    val (normal,exceptional) = dest_disj alternatives
    val (ws,b) = strip_exists normal
    fun named s = hd (filter (fn v => fst(dest_var v) = s) ws)
    val n = named "n" and code = named "code"
    fun normal_with r = list_mk_abs(args,list_mk_conj [current,saved,
      mk_disj(list_mk_exists(ws,mk_conj(b,r)),exceptional)])
  in
    (normal_with ``SUC ^n < LENGTH ^code \/ SUC ^n = LENGTH ^code``,
     list_mk_abs(args,list_mk_conj [current,saved,
       list_mk_exists(ws,mk_conj(b,``SUC ^n = LENGTH ^code``))]),
     list_mk_abs(args,list_mk_conj [current,saved,exceptional]),length ws)
  end;

Theorem ld_recursive_combined_phase_choice_intro[local]:
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t ==>
  (^ld_recursive_combined_phase_choice) vs0 CT stk un gn j t
Proof
  BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_OR >> conj_tac
  >- (rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_tac >> conj_tac >- first_assum ACCEPT_TAC >>
      pop_assum strip_assume_tac >>
      `n < LENGTH code` by metis_tac[LENGTH_NIL, arithmeticTheory.NOT_ZERO_LT_ZERO] >>
      decide_tac) >> simp[]
QED

(* Push only the newly introduced disjunction through the known binder
   spine. In particular this conversion never descends into saved data. *)
fun ld_phase_exists_or_conv 0 = REWR_CONV LEFT_AND_OVER_OR
  | ld_phase_exists_or_conv n =
      QUANT_CONV (ld_phase_exists_or_conv (n-1)) THENC
      HO_REWR_CONV EXISTS_OR_THM;

Theorem ld_recursive_combined_phase_split[local]:
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t ==>
  (^ld_recursive_combined_inside) vs0 CT stk un gn j t \/
  (^ld_recursive_combined_complete) vs0 CT stk un gn j t \/
  (^ld_recursive_combined_exceptional) vs0 CT stk un gn j t
Proof
  disch_then (mp_tac o MATCH_MP ld_recursive_combined_phase_choice_intro) >>
  BETA_TAC >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (LAND_CONV
    (ld_phase_exists_or_conv ld_combined_phase_binders))))) >>
  CONV_TAC (LAND_CONV
    (RAND_CONV (REWR_CONV LEFT_AND_OVER_OR) THENC
     REWR_CONV LEFT_AND_OVER_OR THENC
     LAND_CONV (RAND_CONV (REWR_CONV LEFT_AND_OVER_OR) THENC
                REWR_CONV LEFT_AND_OVER_OR) THENC
     REWR_CONV (GSYM DISJ_ASSOC))) >>
  disch_then ACCEPT_TAC
QED

(* Membership travels with the projected execution stack, independently of
   the relational witnesses retained by the combined candidate. *)
val ld_recursive_member_candidate = ``\vs0 CT stk un gn j t.
  MEM gn CT.ctx_functions /\
  (!f i st tv. MEM (f,i,st,tv) stk ==> MEM f CT.ctx_functions) /\
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t``;

val ld_recursive_member_fixed_goals =
  let
    val (p,body) = dest_forall (concl ld_frame_reachable_projected_ind)
    val (clauses,_) = dest_imp body
  in map (ld_fix_combined_environment o
    subst [p |-> ld_recursive_member_candidate]) (strip_conj clauses) end;
val [ld_recursive_member_entry_goal,ld_recursive_member_next_goal,
     ld_recursive_member_block_goal,ld_recursive_member_call_goal,
     ld_recursive_member_return_goal] = ld_recursive_member_fixed_goals;

fun ld_head_beta_conv tm =
  (BETA_CONV ORELSEC RATOR_CONV ld_head_beta_conv) tm;

val ld_member_entry_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_member_entry_goal``;

Theorem ld_recursive_member_entry_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_member_entry_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> mp_tac ld_recursive_combined_entry_clause_static >>
  (impl_tac >- simp[]) >> disch_tac >> rpt gen_tac >> strip_tac >>
  ntac 7 (CONV_TAC ld_head_beta_conv) >>
  conj_tac >- (drule lookup_function_MEM >> simp[]) >>
  conj_tac >- simp[] >>
  first_x_assum irule >> simp[] >> metis_tac[]
QED

val ld_member_beta_conv = EVERY_CONV (List.tabulate (7, K ld_head_beta_conv));

val ld_member_block_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_member_block_goal``;

Theorem ld_recursive_member_block_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_member_block_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> mp_tac ld_recursive_combined_block_clause_static >>
  (impl_tac >- simp[]) >> disch_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(^ld_recursive_member_candidate) _ _ _ _ _ _ _`
    (strip_assume_tac o CONV_RULE ld_member_beta_conv) >>
  CONV_TAC ld_member_beta_conv >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  first_x_assum irule >>
  rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`fuel`, `inst`, `s`] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

val ld_member_call_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_member_call_goal``;

Theorem ld_recursive_member_call_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_member_call_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >> mp_tac ld_recursive_combined_call_clause_static >>
  (impl_tac >- simp[]) >> disch_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(^ld_recursive_member_candidate) _ _ _ _ _ _ _`
    (strip_assume_tac o CONV_RULE ld_member_beta_conv) >>
  CONV_TAC ld_member_beta_conv >>
  conj_tac >- (irule lookup_function_MEM >> goal_assum (drule_at Any)) >>
  conj_tac >- (
    qpat_x_assum `(^ld_recursive_combined_candidate) _ _ _ _ _ _ _` kall_tac >>
    qpat_x_assum `!stk tn caller inv s nm ops callee args cs s1 inst. _` kall_tac >>
    simp_tac (srw_ss()) [MEM] >> metis_tac[]) >>
  qpat_x_assum `!stk tn caller inv s nm ops callee args cs s1 inst. _`
    (drule_at (Pat `(^ld_recursive_combined_candidate) _ _ _ _ _ _ _`)) >>
  disch_then irule >> rpt (conj_tac >- first_assum ACCEPT_TAC) >>
  qexistsl [`args`, `cs`, `nm`, `ops`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_stage_member_distinct_labels[local]:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  o1_ctx_shape CS /\ MEM gn CT.ctx_functions ==>
  ALL_DISTINCT (MAP (\b. b.bb_label) gn.fn_blocks)
Proof
  strip_tac >>
  `?fn a b. MEM fn CS.ctx_functions /\
    lower_dload_function_supply a fn = (gn,b)` by
    (qpat_assum `ctx_pass_stage _ _ _ _ _` mp_tac >>
     qpat_assum `MEM gn CT.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     rw[o1PassContractTheory.ctx_pass_stage_def, LIST_REL_EL_EQN, MEM_EL] >>
     first_x_assum (qspec_then `n` mp_tac) >>
     (impl_tac >- fs[]) >> strip_tac >>
     gvs[o1PassContractTheory.fn_pass_step_def, AllCaseEqs()] >> metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `MEM fn CS.ctx_functions` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     simp[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, wf_function_def] >> metis_tac[]) >>
  drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
  fs[fn_labels_def]
QED

fun ld_under_exists_conv 0 c = c
  | ld_under_exists_conv n c = QUANT_CONV (ld_under_exists_conv (n-1) c);

(* Completion opcode selection preserves the whole completed body. *)
val (ld_recursive_combined_opcode_choice,ld_recursive_combined_nonmacro_complete) =
  let
    val (args,body) = strip_abs ld_recursive_combined_complete
    val [current,saved,normal] = strip_conj body
    val (ws,b) = strip_exists normal
    val i = hd (filter (fn v => fst(dest_var v) = "i") ws)
    fun wrap r = list_mk_abs(args,list_mk_conj [current,saved,
      list_mk_exists(ws,mk_conj(b,r))])
  in (wrap ``^i.inst_opcode = DLOADBYTES \/ ^i.inst_opcode = DLOAD \/
          (^i.inst_opcode <> DLOADBYTES /\ ^i.inst_opcode <> DLOAD)``,
      wrap ``^i.inst_opcode <> DLOADBYTES /\ ^i.inst_opcode <> DLOAD``) end;

Theorem ld_recursive_combined_opcode_choice_intro[local]:
  (^ld_recursive_combined_complete) vs0 CT stk un gn j t ==>
  (^ld_recursive_combined_opcode_choice) vs0 CT stk un gn j t
Proof
  BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_tac >> conj_tac >- first_assum ACCEPT_TAC >>
  Cases_on `i.inst_opcode = DLOADBYTES` >> simp[]
QED

Theorem ld_opcode_distribute[local]:
  b /\ (p \/ q \/ r) <=> (b /\ p) \/ (b /\ q) \/ (b /\ r)
Proof
  metis_tac[]
QED

Theorem ld_completion_reassociate[local]:
  ((((b /\ s) /\ a) /\ h) /\ c) /\ r <=>
  (((b /\ (r /\ c)) /\ s) /\ a) /\ h
Proof
  metis_tac[]
QED

fun ld_opcode_exists_or_conv 0 = REWR_CONV ld_opcode_distribute
  | ld_opcode_exists_or_conv n =
      QUANT_CONV (ld_opcode_exists_or_conv (n-1)) THENC
      HO_REWR_CONV EXISTS_OR_THM THENC
      RAND_CONV (HO_REWR_CONV EXISTS_OR_THM);

Theorem ld_recursive_combined_opcode_split[local]:
  (^ld_recursive_combined_complete) vs0 CT stk un gn j t ==>
  (^ld_recursive_combined_bytes_complete) vs0 CT stk un gn j t \/
  (^ld_recursive_combined_load_complete) vs0 CT stk un gn j t \/
  (^ld_recursive_combined_nonmacro_complete) vs0 CT stk un gn j t
Proof
  disch_then (mp_tac o MATCH_MP ld_recursive_combined_opcode_choice_intro) >>
  BETA_TAC >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_opcode_exists_or_conv ld_combined_phase_binders)))) >>
  CONV_TAC (LAND_CONV
    (RAND_CONV (REWR_CONV LEFT_AND_OVER_OR THENC
      RAND_CONV (REWR_CONV LEFT_AND_OVER_OR)) THENC
     REWR_CONV LEFT_AND_OVER_OR THENC
     RAND_CONV (REWR_CONV LEFT_AND_OVER_OR))) >>
  CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_under_exists_conv ld_combined_phase_binders
      (REWR_CONV ld_completion_reassociate)))))) >>
  CONV_TAC (LAND_CONV (RAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_under_exists_conv ld_combined_phase_binders
      (REWR_CONV ld_completion_reassociate))))))) >>
  disch_then ACCEPT_TAC
QED

val ld_recursive_combined_singleton_choice =
  let
    val (args,body) = strip_abs ld_recursive_combined_complete
    val [current,saved,normal] = strip_conj body
    val (ws,bc) = strip_exists normal
    val b = fst(dest_conj bc)
    fun restrict tm =
      let val (_,body) = strip_abs tm
          val (_,nb) = strip_exists (last (strip_conj body))
          val anchored = fst(dest_conj nb)
          val sliced = fst(dest_conj anchored)
          val restricted = fst(dest_conj sliced)
      in snd(dest_conj restricted) end
    val rs = map restrict [ld_recursive_combined_restore_ordinary_zero,
      ld_recursive_combined_external_zero,ld_recursive_combined_alloca_zero]
  in list_mk_abs(args,list_mk_conj [current,saved,
    list_mk_exists(ws,mk_conj(b,list_mk_disj rs))]) end;

(* Opcode classification for a single non-macro instruction; kept apart so
   the 200-way case split runs without the proof's assumptions. *)
Theorem ld_singleton_opcode_class[local]:
  !op. op <> PHI /\ op <> GETFMP /\
       op <> FMP_PARAM /\ op <> MEMTOP /\ op <> DLOADBYTES /\ op <> DLOAD /\
       op <> INVOKE /\ ~is_terminator op ==>
       MEM op ^ld_restore_ordinary_opcodes \/
       MEM op [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] \/
       op = ALLOCA
Proof
  Cases >> simp[is_terminator_def]
QED

Theorem ld_recursive_combined_singleton_choice_intro[local]:
  o1_ctx_shape CS /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\ ~(^ld_recursive_decode_tail) gn j t /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z ==>
  ((^ld_recursive_combined_nonmacro_complete) vs0 CT stk un gn j t ==>
   (^ld_recursive_combined_singleton_choice) vs0 CT stk un gn j t)
Proof
  strip_tac >> BETA_TAC >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  ho_match_mp_tac MONO_AND >> conj_tac >- simp[] >>
  rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
  disch_tac >> conj_tac
  >- (pop_assum (ACCEPT_TAC o CONJUNCT1 o CONJUNCT1)) >>
  RULE_L_ASSUM_TAC CONJUNCTS >>
  qpat_x_assum `?cpre cpost gpre gpost observed out. _`
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  qpat_x_assum `?stk PG G. frame_reachable_while _ _ _ _ _ _ _ _ _ _ /\ _`
    (REPEAT_TCL CHOOSE_THEN (REPEAT_TCL CONJUNCTS_THEN assume_tac)) >>
  `code = [i]` by
    (qpat_x_assum `lower_dload_inst_supply a1 i = _` mp_tac >>
     simp[lower_dload_inst_supply_def]) >>
  `n = 0` by
    (qpat_assum `SUC n = LENGTH code` mp_tac >>
     qpat_assum `code = [i]` SUBST1_TAC >> simp[NoAsms]) >>
  `t = ta /\ un = ua /\ j = i` by
    (qpat_assum `(n = 0 /\ t = ta /\ _) \/ _` mp_tac >>
     qpat_assum `n = 0` SUBST1_TAC >> qpat_assum `code = [i]` SUBST1_TAC >>
     simp[NoAsms]) >>
  `opaque_use_ok fn` by
    (qpat_assum `o1_ctx_shape CS` mp_tac >>
     qpat_assum `CS.ctx_functions = _` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >>
     fs[o1PassContractTheory.o1_ctx_shape_def, EVERY_MEM,
       o1PassContractTheory.o1_fn_shape_def, unitShapeDefsTheory.fn_shape_ok_def]) >>
  `MEM i (fn_insts fn)` by
    (qpat_assum `active_inst fn i s` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     simp[active_inst_def,fn_insts_def,o1PassContractTheory.fn_insts_blocks_MEM] >>
     metis_tac[EL_MEM]) >>
  `fn_ptr_ok P fn` by
    (first_x_assum irule >> simp[]) >>
  `i.inst_opcode <> MEMTOP /\ i.inst_opcode <> FMP_PARAM /\
   i.inst_opcode <> GETFMP` by
    (qpat_assum `fn_ptr_ok P fn` mp_tac >>
     qpat_assum `MEM i (fn_insts fn)` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >>
     strip_tac >> strip_tac >>
     drule_all ld_fn_ptr_excluded_opcodes >> simp[MEM] >> metis_tac[]) >>
  `i.inst_opcode <> PHI` by
    (qpat_assum `step_inst fuel CT j t = OK z` mp_tac >>
     qpat_assum `j = i` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
     rpt strip_tac >> gvs[venomExecSemanticsTheory.step_inst_def,
       venomExecSemanticsTheory.step_inst_base_def]) >>
  Q.SUBGOAL_THEN `MEM i.inst_opcode ^ld_restore_ordinary_opcodes \/
    MEM i.inst_opcode ^ld_external_opcodes \/ i.inst_opcode = ALLOCA` ASSUME_TAC
  >- (qpat_assum `j = i` SUBST_ALL_TAC >>
     qspec_then `i.inst_opcode` mp_tac ld_singleton_opcode_class >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
     disch_then ACCEPT_TAC) >>
  `LIST_REL (\A g. FINITE A /\
     CARD A <= LENGTH (FILTER (\ii. ii.inst_opcode = DLOAD) (fn_insts g)))
     (A::suspended) (fn::MAP (\f. f.cf_fn) (MAP ld_erase_frame astk))` by
    (qpat_assum `LIST_REL _ (A::suspended) _` mp_tac >>
     simp[NoAsms, MAP_MAP_o, combinTheory.o_DEF, ld_erase_frame_def]) >>
  Q.SUBGOAL_THEN `^ld_guarded_source` ASSUME_TAC
  >- (Cases_on `decode_stop G tn fn s`
     >- (qpat_x_assum `~(^ld_recursive_decode_tail) gn j t` mp_tac >>
         qpat_assum `j = i` SUBST1_TAC >> BETA_TAC >>
         qpat_assum `t = ta` SUBST_ALL_TAC >>
         qpat_assum `V = set (fn_ir_vars fn)` SUBST_ALL_TAC >>
         qpat_assum `U = _` SUBST_ALL_TAC >>
         drule_all ld_recursive_decode_cut >> strip_tac >>
         Q.SUBGOAL_THEN `?bb. lookup_block ta.vs_current_bb gn.fn_blocks = SOME bb /\
            get_instruction bb ta.vs_inst_idx = SOME i /\
            decode_abort_prefix_at bb ta` ASSUME_TAC
         >- (qexists_tac `gb` >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
         disch_then (fn no => first_assum (CONTR_TAC o MP (NOT_ELIM no)))) >>
     qexistsl_tac [`stk'`, `PG`, `G`] >> asm_rewrite_tac[]) >>
  qpat_x_assum `MEM i.inst_opcode ^ld_restore_ordinary_opcodes \/ _`
    (DISJ_CASES_THEN2 assume_tac (DISJ_CASES_THEN assume_tac)) >>
  asm_rewrite_tac[]
QED

Theorem ld_singleton_reassociate[local]:
  (((b /\ s) /\ a) /\ h) /\ r <=> (((b /\ r) /\ s) /\ a) /\ h
Proof
  metis_tac[]
QED

Theorem ld_recursive_combined_singleton_split[local]:
  o1_ctx_shape CS /\ mem_inv dload_headroom_ok CS vs0 /\
  callee_first names CS.ctx_functions /\ ~(^ld_recursive_decode_tail) gn j t /\
  (!g. MEM g CS.ctx_functions ==> fn_ptr_ok P g) /\
  ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
  step_inst fuel CT j t = OK z ==>
  ((^ld_recursive_combined_nonmacro_complete) vs0 CT stk un gn j t ==>
   (^ld_recursive_combined_restore_ordinary_zero) vs0 CT stk un gn j t \/
   (^ld_recursive_combined_external_zero) vs0 CT stk un gn j t \/
   (^ld_recursive_combined_alloca_zero) vs0 CT stk un gn j t)
Proof
  disch_then (fn env =>
    disch_then (mp_tac o MATCH_MP
      (MATCH_MP ld_recursive_combined_singleton_choice_intro env))) >>
  BETA_TAC >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_opcode_exists_or_conv ld_combined_phase_binders)))) >>
  CONV_TAC (LAND_CONV
    (RAND_CONV (REWR_CONV LEFT_AND_OVER_OR THENC
      RAND_CONV (REWR_CONV LEFT_AND_OVER_OR)) THENC
     REWR_CONV LEFT_AND_OVER_OR THENC
     RAND_CONV (REWR_CONV LEFT_AND_OVER_OR))) >>
  CONV_TAC (LAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_under_exists_conv ld_combined_phase_binders
      (REWR_CONV ld_singleton_reassociate)))))) >>
  CONV_TAC (LAND_CONV (RAND_CONV (LAND_CONV (RAND_CONV (RAND_CONV
    (ld_under_exists_conv ld_combined_phase_binders
      (REWR_CONV ld_singleton_reassociate))))))) >>
  CONV_TAC (LAND_CONV (RAND_CONV (RAND_CONV (RAND_CONV (RAND_CONV
    (ld_under_exists_conv ld_combined_phase_binders
      (REWR_CONV ld_singleton_reassociate))))))) >>
  disch_then ACCEPT_TAC
QED

val ld_member_next_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_member_next_goal``;

Theorem ld_recursive_member_next_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_member_next_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  qpat_x_assum `o1_initial_state_ok vs0 /\ _` strip_assume_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(^ld_recursive_member_candidate) _ _ _ _ _ _ _`
    (strip_assume_tac o CONV_RULE ld_member_beta_conv) >>
  CONV_TAC ld_member_beta_conv >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_assum `(^ld_recursive_combined_candidate) _ _ _ _ _ _ _`
    (fn th => let val candidate = BETA_RULE th in
        assume_tac (CONJUNCT1 candidate) >>
        assume_tac (CONJUNCT1 (CONJUNCT2 candidate)) end) >>
  drule ld_recursive_combined_phase_split >>
  disch_then (DISJ_CASES_THEN2 assume_tac mp_tac)
  >- (irule ld_recursive_combined_prefix_next >>
      rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- suspend "complete" >>
  qpat_x_assum `(^ld_recursive_combined_exceptional) _ _ _ _ _ _ _`
    (mp_tac o CONJUNCT2 o CONJUNCT2 o BETA_RULE) >>
  `ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
    (drule_all ld_stage_member_distinct_labels >> disch_then ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac)
  >- (irule ld_recursive_combined_exceptional_next >>
      rpt (conj_tac >- first_assum ACCEPT_TAC) >>
      conj_tac >- (qexists_tac `fuel` >> first_assum ACCEPT_TAC) >>
      conj_tac >- first_assum ACCEPT_TAC >>
      qexistsl [`gb`, `copypos`, `endpos`] >>
      rpt conj_tac >> first_assum ACCEPT_TAC) >>
  suspend "decode_tail"
QED

Resume ld_recursive_member_next_clause_static[decode_tail]:
  irule ld_recursive_combined_decode_next >> rpt conj_tac >>
  FIRST [first_assum ACCEPT_TAC, BETA_TAC >> first_assum ACCEPT_TAC,
         qexists_tac `fuel` >> first_assum ACCEPT_TAC]
QED

Resume ld_recursive_member_next_clause_static[complete]:
  `ptr_discipline lo CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     qpat_assum `lo = vs0.vs_alloca_next` SUBST1_TAC >>
     metis_tac[lowerDloadReachableFloorTheory.ld_o1_src_inv_frontier_discipline_static]) >>
  `?P. !g. MEM g CS.ctx_functions ==> fn_ptr_ok P g` by
    (qpat_assum `ptr_discipline lo CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[ptr_discipline_def, EVERY_MEM] >>
     metis_tac[]) >>
  `mem_inv dload_offset_ok CS vs0 /\ mem_inv dload_headroom_ok CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[o1PassContractTheory.o1_src_inv_def]) >>
  drule ld_recursive_combined_opcode_split >>
  disch_then (DISJ_CASES_THEN2 assume_tac mp_tac)
  >- (irule (CONV_RULE (ONCE_DEPTH_CONV
        (REWR_CONV (BETA_CONV ``^ld_static_run vs0``)))
        ld_recursive_combined_bytes_next_static) >>
      rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- (irule (CONV_RULE (ONCE_DEPTH_CONV
        (REWR_CONV (BETA_CONV ``^ld_static_run vs0``)))
        ld_recursive_combined_load_next_static) >>
      rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  suspend "nonmacro"
QED
Resume ld_recursive_member_next_clause_static[nonmacro]:
  Cases_on `(^ld_recursive_decode_tail) fn inst s`
  >- (`ALL_DISTINCT (MAP (\b. b.bb_label) fn.fn_blocks)` by
        (drule_all ld_stage_member_distinct_labels >> disch_then ACCEPT_TAC) >>
      irule ld_recursive_combined_decode_next >> rpt conj_tac >>
      FIRST [first_assum ACCEPT_TAC, qexists_tac `fuel` >> first_assum ACCEPT_TAC]) >>
  drule_all ld_recursive_combined_singleton_split >>
  disch_then (DISJ_CASES_THEN2 assume_tac mp_tac)
  >- (irule ld_recursive_combined_restore_ordinary_next >>
      rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  disch_then (DISJ_CASES_THEN2 assume_tac assume_tac)
  >- (irule ld_recursive_combined_external_next >>
      rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC) >>
  irule ld_recursive_combined_alloca_next >>
  rpt conj_tac >> goal_assum (drule_at Any) >> first_assum ACCEPT_TAC
QED
Finalise ld_recursive_member_next_clause_static[local]

Theorem ld_recursive_member_next_clause[local]:
  ^ld_member_next_header
Proof
  CONV_TAC (DEPTH_CONV BETA_CONV) >> disch_tac >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) ld_recursive_member_next_clause_static) >>
  rule_assum_tac (REWRITE_RULE [o1PassContractTheory.o1_run_state_ok_def]) >>
  asm_simp_tac bool_ss []
QED
val _ = save_thm ("ld_recursive_member_next_clause",
                  ld_recursive_member_next_clause);

(* Curry the complete witness as one premise; matching must not flatten its
   saved certificates into a global premise search. *)
val ld_pop_witness_first_static_goal =
  let val (pre,res) = dest_imp (concl ld_recursive_paired_return_pop_static)
      val rest = subst [ld_combined_return_witness |-> boolSyntax.T] pre
      val heads = map (fn name =>
        valOf (List.find (fn v => fst (dest_var v) = name) (free_vars rest)))
        ["sf", "astail", "tf", "gtail"]
  in mk_imp(ld_combined_return_witness,
       list_mk_forall(heads,mk_imp(rest,res))) end;

Theorem ld_pop_witness_first_static[local]:
  ^ld_pop_witness_first_static_goal
Proof
  disch_tac >> rpt gen_tac >> disch_tac >>
  mp_tac ld_recursive_paired_return_pop_static >>
  pure_asm_rewrite_tac[AND_CLAUSES, IMP_CLAUSES] >>
  simp_tac (srw_ss()) []
QED

val ld_restore_witness_first_static_goal =
  let val (_,body) = strip_forall (concl ld_recursive_return_restore_static)
      val (pre,res) = dest_imp body
      val popbody = #1 (dest_conj (#2 (dest_conj pre)))
      val rest = subst [ld_combined_return_witness |-> boolSyntax.T,
                       popbody |-> boolSyntax.T] pre
      val params = map (fn name =>
        valOf (List.find (fn v => fst (dest_var v) = name) (free_vars rest)))
        ["gtail", "D", "names"]
  in mk_imp(ld_combined_return_witness,mk_imp(popbody,
       list_mk_forall(params,mk_imp(rest,res)))) end;

Theorem ld_restore_witness_first_static[local]:
  ^ld_restore_witness_first_static_goal
Proof
  disch_tac >> disch_tac >> rpt gen_tac >> disch_tac >>
  mp_tac (SPEC_ALL ld_recursive_return_restore_static) >>
  (impl_tac >- (pure_asm_rewrite_tac[AND_CLAUSES, IMP_CLAUSES] >>
    simp_tac (srw_ss()) [])) >>
  disch_then ACCEPT_TAC
QED

val ld_member_return_header = ``
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==> ^ld_recursive_member_return_goal``;

Theorem ld_recursive_member_return_clause_static[local]:
  ^(subst [``o1_run_state_ok`` |-> ld_static_run] ld_member_return_header)
Proof
  strip_tac >> rule_assum_tac BETA_RULE >>
  qpat_x_assum `o1_initial_state_ok vs0 /\ _` strip_assume_tac >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `(^ld_recursive_member_candidate) _ _ _ _ _ _ _`
    (strip_assume_tac o CONV_RULE ld_member_beta_conv) >>
  CONV_TAC ld_member_beta_conv >>
  conj_tac >- (qpat_assum `!f i st tv. MEM (f,i,st,tv) _ ==> MEM f _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> metis_tac[]) >>
  conj_tac >- (qpat_assum `!f i st tv. MEM (f,i,st,tv) _ ==> MEM f _` mp_tac >>
    POP_ASSUM_LIST (K ALL_TAC) >> simp[MEM] >> metis_tac[]) >>
  drule_all (CONV_RULE (ONCE_DEPTH_CONV
    (REWR_CONV (BETA_CONV ``^ld_static_run vs0``)))
    ld_recursive_combined_return_anchor_static) >> strip_tac >>
  qpat_x_assum `(^ld_recursive_combined_return_zero) _ _ _ _ _ _ _`
    (CONJUNCTS_THEN2 assume_tac
      (CONJUNCTS_THEN2 assume_tac
        (REPEAT_TCL CHOOSE_THEN (fn th =>
          (mk_asm "return_body" th) >> strip_assume_tac th))) o BETA_RULE) >>
  TRY (qpat_x_assum `0 < n` mp_tac >> simp[] >> NO_TAC) >>
  namedCases_on `gstk` ["", "tf gtail"]
  >- (qpat_x_assum `(_::_) = MAP _ []` mp_tac >>
      simp_tac (srw_ss()) [MAP, NOT_CONS_NIL]) >>
  namedCases_on `astk` ["", "sf astail"]
  >- (qpat_x_assum `LENGTH [] = LENGTH (_::_)` mp_tac >>
      simp_tac (srw_ss()) [LENGTH]) >>
  qpat_x_assum `(_::_) = MAP _ (tf::gtail)` mp_tac >>
  simp_tac (srw_ss()) [MAP, CONS_11, pairTheory.PAIR_EQ] >> strip_tac >>
  qpat_x_assum `rinst = i` SUBST_ALL_TAC >>
  qpat_x_assum `s_end = s` SUBST_ALL_TAC >>
  qpat_x_assum `s = ta` SUBST_ALL_TAC >>
  qpat_x_assum `caller = tf.lf_fn` SUBST_ALL_TAC >>
  qpat_x_assum `inv' = tf.lf_inst` SUBST_ALL_TAC >>
  qpat_x_assum `saved = tf.lf_state` SUBST_ALL_TAC >>
  asm "return_body" (qspecl_then [`sf`, `astail`, `tf`, `gtail`]
    (drule_at (Pat `bind_outputs _ _ _ = SOME _`)) o
    MATCH_MP (BETA_RULE ld_pop_witness_first_static)) >>
  disch_then (drule_at (Pat `step_inst _ _ _ _ = IntRet _ _`)) >>
  disch_then (qspecl_then [`names`, `D`] mp_tac) >>
  impl_tac
  >- (rpt conj_tac >> simp_tac (srw_ss()) [] >> first_assum ACCEPT_TAC) >>
  disch_then (REPEAT_TCL CHOOSE_THEN (fn th =>
    mk_asm "return_pop" th >> strip_assume_tac th)) >>
  asm "return_body" (fn th =>
    asm "return_pop" (qspecl_then [`gtail`, `D`, `names`] mp_tac o MATCH_MP
      (MATCH_MP (BETA_RULE ld_restore_witness_first_static) th))) >>
  impl_tac
  >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >>
      simp_tac (srw_ss()) []) >>
  simp_tac (srw_ss()) [LET_THM] >>
  strip_tac >>
  qpat_assum `active_inst tf.lf_fn inst' _`
    (fn th => simp_tac (srw_ss()) [th]) >>
  first_x_assum irule >> first_assum ACCEPT_TAC
QED

Theorem ld_recursive_combined_coverage_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  !stk PG G un gn j t.
    frame_reachable vs0 CT stk PG G un gn j t ==>
    (^ld_recursive_combined_candidate) vs0 CT
      (MAP (\f. (f.cf_fn,f.cf_inst,f.cf_state,f.cf_tvar)) stk) un gn j t
Proof
  disch_then (fn env =>
    map_every (fn producer =>
      assume_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (MATCH_MP (CONV_RULE (ONCE_DEPTH_CONV
        (REWR_CONV (BETA_CONV ``^ld_static_run vs0``))) producer) env)))
      [ld_recursive_member_entry_clause_static, ld_recursive_member_next_clause_static,
       ld_recursive_member_block_clause_static, ld_recursive_member_call_clause_static,
       ld_recursive_member_return_clause_static]) >>
  qspec_then `\stk un gn j t.
    (^ld_recursive_member_candidate) vs0 CT stk un gn j t`
    mp_tac ld_frame_reachable_fixed_projected_ind >>
  CONV_TAC (REDEPTH_CONV BETA_CONV) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >>
  disch_then (fn coverage =>
    rpt gen_tac >>
    disch_then (mp_tac o MATCH_MP (SPEC_ALL coverage))) >>
  disch_then (ACCEPT_TAC o CONJUNCT2 o CONJUNCT2)
QED

Theorem ld_recursive_combined_coverage:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions /\
  lo = vs0.vs_alloca_next ==>
  !stk PG G un gn j t.
    frame_reachable vs0 CT stk PG G un gn j t ==>
    (^ld_recursive_combined_candidate) vs0 CT
      (MAP (\f. (f.cf_fn,f.cf_inst,f.cf_state,f.cf_tvar)) stk) un gn j t
Proof
  strip_tac >> match_mp_tac ld_recursive_combined_coverage_static >>
  gvs[o1PassContractTheory.o1_run_state_ok_def]
QED

Theorem ld_reachable_request_observation_static:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ (o1_initial_state_ok vs0 /\ vs0.vs_fmp = vs0.vs_initial_fmp /\ code_layout_valid vs0) /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions ==>
  !stk PG G un gn j t fuel t'.
    frame_reachable vs0 CT stk PG G un gn j t /\ active_inst gn j t /\
    j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = OK t' /\
    LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
    un.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
      (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
    un.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
      (t.vs_transient t.vs_call_ctx.cc_address)
Proof
  strip_tac >>
  `ptr_discipline vs0.vs_alloca_next CS vs0` by
    metis_tac[lowerDloadReachableFloorTheory.ld_o1_src_inv_frontier_discipline_static] >>
  `?P. !g. MEM g CS.ctx_functions ==> fn_ptr_ok P g` by
    (qpat_assum `ptr_discipline _ CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[ptr_discipline_def, EVERY_MEM] >>
     metis_tac[]) >>
  `taint_within D CS vs0 /\ mem_inv dload_headroom_ok CS vs0` by
    (qpat_assum `o1_src_inv D CS vs0` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[o1PassContractTheory.o1_src_inv_def]) >>
  rpt gen_tac >> strip_tac >>
  mp_tac (Q.INST [`lo` |-> `vs0.vs_alloca_next`] ld_recursive_combined_coverage_static) >>
  (impl_tac >- (rpt conj_tac >> simp[])) >>
  disch_then (qspecl_then [`stk`, `PG`, `G`, `un`, `gn`, `j`, `t`] mp_tac) >>
  (impl_tac >- first_assum ACCEPT_TAC) >>
  disch_tac >>
  irule ld_recursive_combined_request_observation >>
  rpt conj_tac >> goal_assum (drule_at Any) >>
  qexistsl [`P`, `fuel`, `names`, `t'`] >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Theorem ld_reachable_request_observation:
  ctx_pass_stage rpolicy (CFP_Simple VP_LowerDload) view CS CT /\
  dead_wf D /\ o1_ctx_shape CS /\ o1_run_state_ok vs0 /\
  o1_src_inv D CS vs0 /\ callee_first names CS.ctx_functions ==>
  !stk PG G un gn j t fuel t'.
    frame_reachable vs0 CT stk PG G un gn j t /\ active_inst gn j t /\
    j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = OK t' /\
    LENGTH t.vs_requests < LENGTH t'.vs_requests ==>
    un.t_stor SUBSET D.d_stor t.vs_call_ctx.cc_address
      (t.vs_accounts t.vs_call_ctx.cc_address).storage /\
    un.t_trans SUBSET D.d_trans t.vs_call_ctx.cc_address
      (t.vs_transient t.vs_call_ctx.cc_address)
Proof
  strip_tac >> match_mp_tac ld_reachable_request_observation_static >>
  gvs[o1PassContractTheory.o1_run_state_ok_def]
QED

Theorem ld_macro_opcode_not_halt[local]:
  MEM j.inst_opcode [ALLOCA; ADD; CODECOPY; MLOAD] ==>
  step_inst fuel CT j t <> Halt h
Proof
  simp[MEM] >> strip_tac >>
  simp[step_inst_non_invoke] >>
  pure_rewrite_tac[step_inst_base_def] >> asm_rewrite_tac[] >>
  pure_rewrite_tac[opcode_case_def] >>
  simp[exec_alloca_def, exec_pure2_def, exec_read1_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[AllCaseEqs()]
QED

Theorem ld_supply_halt_singleton:
  lower_dload_inst_supply a i = (code,b) /\ MEM j code /\
  j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = Halt h ==>
  code = [i] /\ j = i
Proof
  Cases_on `i.inst_opcode = DLOAD`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >>
      qpat_x_assum `step_inst _ _ _ _ = Halt _` mp_tac >>
      simp[ld_macro_opcode_not_halt]) >>
  Cases_on `i.inst_opcode = DLOADBYTES`
  >- (gvs[lower_dload_inst_supply_def, AllCaseEqs()] >>
      rpt strip_tac >> gvs[] >>
      qpat_x_assum `step_inst _ _ _ _ = Halt _` mp_tac >>
      simp[ld_macro_opcode_not_halt]) >>
  simp[lower_dload_inst_supply_def] >> rpt strip_tac >> gvs[]
QED

(* Same normal witness, strengthened only at its existential boundary. *)
val ld_recursive_halt_zero =
  let
    val (args,body) = strip_abs ld_recursive_combined_base
    val (g1,rest) = dest_conj body
    val (g2,alts) = dest_conj rest
    val (ws,b) = strip_exists (fst (dest_disj alts))
    fun named s = hd (filter (fn v => fst(dest_var v) = s) (ws @ args))
    val n = named "n" and code = named "code" and i = named "i"
    val j = named "j" and t = named "t" and ta = named "ta"
    val un = named "un" and ua = named "ua"
  in list_mk_abs(args,list_mk_conj [g1,g2,list_mk_exists(ws,
       list_mk_conj [b, ``^n = 0``, ``^code = [^i]``,
         ``^j = ^i``, ``^t = ^ta``, ``^un = ^ua``])]) end;

Theorem ld_recursive_combined_halt_anchor:
  (^ld_recursive_combined_candidate) vs0 CT stk un gn j t /\
  j.inst_opcode <> INVOKE /\ step_inst fuel CT j t = Halt h ==>
  (^ld_recursive_halt_zero) vs0 CT stk un gn j t
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `~(^ld_recursive_decode_tail) gn j t` by
    (disch_tac >> drule ld_recursive_decode_tail_window >> strip_tac >>
     qpat_assum `~is_terminator j.inst_opcode` mp_tac >>
     qpat_assum `j.inst_opcode <> INVOKE` mp_tac >>
     drule opcodeClassTheory.step_inst_halt_opcodes >>
     POP_ASSUM_LIST (K ALL_TAC) >> rpt strip_tac >> gvs[is_terminator_def]) >>
  drule_all ld_recursive_combined_base_forget >>
  disch_then (map_every assume_tac o CONJUNCTS o BETA_RULE) >> BETA_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `(?astk gstk. _) \/ _`
    (DISJ_CASES_THEN2 mp_tac strip_assume_tac)
  >- (rpt (ho_match_mp_tac MONO_EXISTS >> gen_tac) >>
      disch_then (fn th => mk_asm "halt_body" th >> strip_assume_tac th) >>
      `MEM j code` by
        (FIRST [qpat_x_assum `j = HD code` SUBST1_TAC >>
                  Cases_on `code` >> fs[],
                qpat_x_assum `j = EL n code` SUBST1_TAC >>
                  irule EL_MEM >> simp[]]) >>
      drule_all ld_supply_halt_singleton >> strip_tac >>
      TRY (qpat_x_assum `0 < n` mp_tac >>
           qpat_x_assum `n < LENGTH code` mp_tac >>
           qpat_x_assum `code = [i]` SUBST1_TAC >> simp[] >> NO_TAC) >>
      conj_tac >- asm "halt_body" ACCEPT_TAC >>
      rpt conj_tac >> FIRST [first_assum ACCEPT_TAC, simp[]]) >>
  drule_all ld_revert_pair_interval_step >>
  disch_then (qspecl_then [`t`, `h`, `ARB`, `fuel`, `CT`] mp_tac) >> simp[]
QED
