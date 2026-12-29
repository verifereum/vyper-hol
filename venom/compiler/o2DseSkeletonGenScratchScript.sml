(* Scratch: dse_round_skeleton generalized over its transform, its
   whole-suffix guard and a per-frame stack invariant; statements only. *)
Theory o2DseSkeletonGenScratch
Ancestors
  ptrStaticDiscipline
  o2DsePair deadStoreElimStructure mem2varDefs mem2varFrame o2FnRowCheck
  o2PtrRow unitTransformDefs contextCodegenRel mem2varBlockSimHelpers
  venomState finite_map pred_set ptrDiscipline venomMemDefs
  taintAgree o1LowerDloadMemoryConsumer codegenRel venomMemProofs
  venomExecSemantics venomInst venomWf venomExecProofs mem2varProofs
  o2PassContract list rich_list contextActiveInstProps decodeStopReach
  ptrSafeRun irSupply
  mem2varInvariant contextRawReachable lowerDloadReachableAlloca
  frameRawProjection allocaCacheProps unitMemInv o2PtrRunDriver
  words venomFnInstsProofs venomMemProps memLocDefs o1PassContract
  o2M2vRevertForwardScratch instIdxIndep frameReachableAssignAlias venomRunIdEquiv
  lowerDloadPtrTaintBounds mem2varReach frameIncomingArgument frameOriginUpdates frameOriginReachable
  frameOriginCacheReach frameAllocationOwnership frameActivationSeparation lowerDloadReachableFloor
  lowerDloadDescriptorObservation m2vRevertForwardCopySource execEquivProofs stateEquiv stateFrame
  stepWriteFootprintBase o1LowerDloadRangeTransport o2PtrProvenance
  o2M2vNoEscapeSplitScratch taintAgreeReadWindow o2WalkReachable
  o2M2vForwardKernelsScratch passSimulationDefs concretizeLayoutLocalReturn
  o2RunGasPrefixScratch[qualified] calleeEntryTaintDrop[qualified]
  o2ConcretizeCutScratch[qualified] gasOracleReplay[qualified] concretizeLayoutCutSafe[qualified]

fun bnorm tm = rhs (concl (QCONV (REDEPTH_CONV BETA_CONV) tm))

val gen_block_pair_g =
  ``\(Tf:ir_function -> ir_function)
     (A:call_frame list -> call_frame list -> (num # num) option list ->
        (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
        venom_state -> venom_state -> bool) stk stk' PG fn s t.
    !s1 inst. enters_block fn s s1 /\ active_inst fn inst s1 ==>
      ?t1 G tn tg. enters_block (Tf fn) t t1 /\
                  A stk stk' PG G tn tg fn inst s1 t1``

val gen_return_pair_g =
  ``\(A:call_frame list -> call_frame list -> (num # num) option list ->
        (string |-> num # num) -> taint -> taint -> ir_function -> instruction ->
        venom_state -> venom_state -> bool) stk stk' PG fn ret se te.
    ?G tn tg inst s t.
      A stk stk' PG G tn tg fn inst s t /\
      inst.inst_opcode = RET /\ ~decode_stop G tn fn s /\
      step_inst_base inst s = IntRet ret se /\ step_inst_base inst t = IntRet ret te``

val gen_run_result_g =
  ``\A TR stk stk' PG fn r r'.
    case r of
      IntRet ret se => ?te. r' = IntRet ret te /\
        (^gen_return_pair_g) A stk stk' PG fn ret se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | OK _ => F
    | Error _ => F``

val gen_block_result_g =
  ``\Tf A TR stk stk' PG fn r r'.
    case r of
      OK se => ?te. r' = OK te /\ ~se.vs_halted /\ ~te.vs_halted /\
        (^gen_block_pair_g) Tf A stk stk' PG fn se te
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^gen_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

val gen_step_result_g =
  ``\Tf A TR stk stk' PG fn inst s t r r'.
    case r of
      OK se =>
        if is_terminator inst.inst_opcode then
          (^gen_block_result_g) Tf A TR stk stk' PG fn r r'
        else ?te. r' = OK te /\
          !inst1. active_inst fn inst1 (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
            ?G1 tn1 tg1. A stk stk' PG G1 tn1 tg1 fn inst1
              (se with vs_inst_idx := SUC s.vs_inst_idx)
              (te with vs_inst_idx := SUC t.vs_inst_idx)
    | Halt _ => TR r r'
    | Abort _ _ => TR r r'
    | IntRet ret se => ?te. r' = IntRet ret te /\
        (^gen_return_pair_g) A stk stk' PG fn ret se te
    | Error _ => F``

(* Tf, Tb, Ti: the transform at function, block and instruction level.
   X: the points whose whole block suffix the instance relates at once; it
   covers every decode stop.  Outside X the transform leaves INVOKE and RET
   unchanged (Ti fn inst = inst at an INVOKE; the RET pair evaluates the
   untransformed instruction).  Mem2Var's instance meets this only with X
   covering, besides the decode stops, its promoted-RETURN expansion and
   the revert-forward points.  FR: the per-frame stack invariant at the
   current source state, handed to the caller at the callee's return. *)
val gen_round_skeleton_statement =
  ``C' = C with ctx_functions := MAP Tf C.ctx_functions /\
    StepRel = (^gen_step_result_g) Tf A TR /\
    BlockRel = (^gen_block_result_g) Tf A TR /\
    RunRel = (^gen_run_result_g) A TR /\
    B = (^gen_block_pair_g) Tf A /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==>
       MEM fn C.ctx_functions /\ active_inst fn inst s /\
       t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==> LIST_REL (FR s) stk stk') /\
    (!stk stk' PG G tn tg fn inst s t r.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       inst.inst_opcode <> INVOKE /\ step_inst_base inst s = r /\ (!e. r <> Error e) ==>
       StepRel stk stk' PG fn inst s t r (step_inst_base (Ti fn inst) t)) /\
    (!fuel stk stk' PG G tn tg fn bb inst s t.
       A stk stk' PG G tn tg fn inst s t /\ X G tn fn inst s /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst /\
       terminates (exec_block fuel C bb s) ==>
       BlockRel stk stk' PG fn (exec_block fuel C bb s)
         (exec_block fuel C' (Tb fn bb) t)) /\
    (!stk stk' PG G tn tg fn inst s t name ops callee args cs.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
       lookup_function name C.ctx_functions = SOME callee /\
       eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
       Ti fn inst = inst /\ wf_function callee /\
       ?f g CP ct.
         eval_operands ops t = SOME args /\
         setup_callee (Tf callee) args t = SOME ct /\
         B (f::stk) (g::stk') CP callee cs ct /\
         !ret se te u.
           (^gen_return_pair_g) A (f::stk) (g::stk') CP callee ret se te /\
           LIST_REL (FR se) (f::stk) (g::stk') /\
           bind_outputs inst.inst_outputs ret.iret_values
             (adopt_return_fmp ret (merge_callee_state s se)) = SOME u ==>
           ?u'. bind_outputs inst.inst_outputs ret.iret_values
                  (adopt_return_fmp ret (merge_callee_state t te)) = SOME u' /\
                StepRel stk stk' PG fn inst s t (OK u) (OK u')) /\
    (!fn. (Tf fn).fn_name = fn.fn_name) /\
    (!fn lbl bb. MEM fn C.ctx_functions /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
       lookup_block lbl (Tf fn).fn_blocks = SOME (Tb fn bb)) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s ==>
       (is_terminator (Ti fn inst).inst_opcode <=> is_terminator inst.inst_opcode) /\
       ((Ti fn inst).inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE)) /\
    (!stk stk' PG G tn tg fn inst s t bb.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst ==>
       get_instruction (Tb fn bb) s.vs_inst_idx = SOME (Ti fn inst)) /\
    (!G tn fn inst s. decode_stop G tn fn s ==> X G tn fn inst s) ==>
    (!fuel ctx inst s. ctx = C ==> !stk stk' PG G tn tg fn t.
      A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
      terminates (step_inst fuel C inst s) ==>
      StepRel stk stk' PG fn inst s t (step_inst fuel C inst s)
         (step_inst fuel C' (Ti fn inst) t)) /\
    (!fuel ctx bb s. ctx = C ==> !stk stk' PG G tn tg fn inst t.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME inst /\
      A stk stk' PG G tn tg fn inst s t /\ terminates (exec_block fuel C bb s) ==>
      BlockRel stk stk' PG fn (exec_block fuel C bb s)
         (exec_block fuel C' (Tb fn bb) t)) /\
    (!fuel ctx fn s. ctx = C ==> !stk stk' PG t.
      wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
      RunRel stk stk' PG fn (run_blocks fuel C fn s)
         (run_blocks fuel C' (Tf fn) t))``

(* Assemble the caller's INVOKE step from the related callee result. *)
Triviality gen_round_invoke_finish:
  ^(bnorm ``StepRel = (^gen_step_result_g) Tf A TR /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==> LIST_REL (FR s) stk stk') /\
    inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
    lookup_function name C'.ctx_functions = SOME (Tf callee) /\
    eval_operands ops t = SOME args /\ setup_callee (Tf callee) args t = SOME ct /\
    (^gen_run_result_g) A TR (sf::stk) (tf::stk') CP callee cr
      (run_blocks fuel C' (Tf callee) ct) /\
    ((?ret se u. cr = IntRet ret se /\ bind_outputs inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state s se)) = SOME u /\ r = OK u) \/
     (?se. cr = Halt se /\ r = Halt se) \/ (?a se. cr = Abort a se /\ r = Abort a se)) /\
    (!ret se te u.
      (^gen_return_pair_g) A (sf::stk) (tf::stk') CP callee ret se te /\
      LIST_REL (FR se) (sf::stk) (tf::stk') /\
      bind_outputs inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state s se)) = SOME u ==>
      ?ut. bind_outputs inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state t te)) = SOME ut /\
        StepRel stk stk' PG fn inst s t (OK u) (OK ut)) ==>
    StepRel stk stk' PG fn inst s t r (step_inst fuel C' inst t)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `_ \/ _ \/ _` strip_assume_tac >>
  qpat_x_assum `cr = _` SUBST_ALL_TAC >>
  qpat_x_assum `(case _ of OK _ => _ | Halt _ => _ | Abort _ _ => _ |
                        IntRet _ _ => _ | Error _ => _)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [])
  >- (rename1 `run_blocks fuel C' (Tf callee) ct = IntRet ret te` >>
      rename1 `r = OK u` >>
      rename1 `bind_outputs _ _ (adopt_return_fmp ret (merge_callee_state s se)) = SOME u` >>
      `LIST_REL (FR se) (sf::stk) (tf::stk')` by
        (rename1 `step_inst_base ri rs = IntRet ret se` >>
         `rs = se` by
           (qpat_x_assum `step_inst_base ri rs = IntRet ret se` mp_tac >>
            simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
         qpat_x_assum `rs = se` SUBST_ALL_TAC >>
         qpat_assum `!a b p g n m f i s t. _ ==> LIST_REL _ _ _`
           (drule_then ACCEPT_TAC)) >>
      qpat_assum `!ret se te u. _ ==> _` (qspecl_then [`ret`, `se`, `te`, `u`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> metis_tac[]) >>
      disch_then (qx_choose_then `ut` strip_assume_tac) >>
      qpat_x_assum `StepRel = _` kall_tac >> simp[Once step_inst_def])
  >- (qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >>
      simp[Once step_inst_def] >> metis_tac[]) >>
  qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >>
  simp[Once step_inst_def] >> metis_tac[]
QED

Triviality gen_round_step_ind_case:
  ^(bnorm ``C' = C with ctx_functions := MAP Tf C.ctx_functions /\
    StepRel = (^gen_step_result_g) Tf A TR /\
    RunRel = (^gen_run_result_g) A TR /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==> LIST_REL (FR s) stk stk') /\
    (!stk stk' PG G tn tg fn inst s t r.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       inst.inst_opcode <> INVOKE /\ step_inst_base inst s = r /\ (!e. r <> Error e) ==>
       StepRel stk stk' PG fn inst s t r (step_inst_base (Ti fn inst) t)) /\
    (!stk stk' PG G tn tg fn inst s t name ops callee args cs.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME (name,ops) /\
       lookup_function name C.ctx_functions = SOME callee /\
       eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
       Ti fn inst = inst /\ wf_function callee /\
       ?sf tf CP ct.
         eval_operands ops t = SOME args /\ setup_callee (Tf callee) args t = SOME ct /\
         B (sf::stk) (tf::stk') CP callee cs ct /\
         !ret se te u.
           (^gen_return_pair_g) A (sf::stk) (tf::stk') CP callee ret se te /\
           LIST_REL (FR se) (sf::stk) (tf::stk') /\
           bind_outputs inst.inst_outputs ret.iret_values
             (adopt_return_fmp ret (merge_callee_state s se)) = SOME u ==>
           ?ut. bind_outputs inst.inst_outputs ret.iret_values
                  (adopt_return_fmp ret (merge_callee_state t te)) = SOME ut /\
                StepRel stk stk' PG fn inst s t (OK u) (OK ut)) /\
    (!fn. (Tf fn).fn_name = fn.fn_name) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s ==>
       (is_terminator (Ti fn inst).inst_opcode <=> is_terminator inst.inst_opcode) /\
       ((Ti fn inst).inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE)) ==>
    !fuel ctx inst s.
      (!p name ops callee args cs.
        inst.inst_opcode = INVOKE /\ decode_invoke inst = SOME p /\ p = (name,ops) /\
        lookup_function name ctx.ctx_functions = SOME callee /\
        eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
        ctx = C ==> !stk stk' PG t.
          wf_function callee /\ B stk stk' PG callee cs t /\ terminates (run_blocks fuel C callee cs) ==>
          RunRel stk stk' PG callee (run_blocks fuel C callee cs) (run_blocks fuel C' (Tf callee) t)) ==>
      ctx = C ==> !stk stk' PG G tn tg fn t.
        A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\ terminates (step_inst fuel C inst s) ==>
        StepRel stk stk' PG fn inst s t (step_inst fuel C inst s) (step_inst fuel C' (Ti fn inst) t)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `inst.inst_opcode = INVOKE`
  >- (mp_tac (Q.INST [`k` |-> `fuel`, `i` |-> `inst`, `r` |-> `step_inst fuel C inst s`]
        reachableFnSimTheory.ld_terminating_invoke_inversion) >>
      impl_tac >- simp[] >>
      disch_then (qx_choose_then `name` (qx_choose_then `ops`
        (qx_choose_then `callee` (qx_choose_then `args` (qx_choose_then `cs`
          (qx_choose_then `cr` (map_every assume_tac o CONJUNCTS))))))) >>
      qpat_assum `!a b p g n m f i s t name ops callee args cs. _ ==> _`
        (drule_all_then strip_assume_tac) >>
      rename1 `B (sf::stk) (tf::stk') CP callee cs ct` >>
      `lookup_function name C'.ctx_functions = SOME (Tf callee)` by simp[lookup_function_map] >>
      `RunRel (sf::stk) (tf::stk') CP callee cr (run_blocks fuel C' (Tf callee) ct)` by
        (qpat_assum `run_blocks fuel C callee cs = cr` (SUBST1_TAC o SYM) >>
         qpat_assum `!p n ops c xs cs. _ ==> C = C ==> _`
           (mp_tac o Q.SPECL [`(name,ops)`, `name`, `ops`, `callee`, `args`, `cs`]) >>
         impl_tac >- asm_rewrite_tac[] >> simp_tac bool_ss [] >>
         disch_then (qspecl_then [`sf::stk`, `tf::stk'`, `CP`, `ct`] mp_tac) >> simp[]) >>
      qpat_x_assum `RunRel (sf::stk) (tf::stk') CP callee _ _`
        (fn th => qpat_x_assum `RunRel = _`
          (assume_tac o BETA_RULE o C PURE_REWRITE_RULE th o single)) >>
      qpat_assum `Ti fn inst = inst` SUBST1_TAC >>
      irule gen_round_invoke_finish >>
      rpt (first_assum (irule_at Any)) >> qexists_tac `FR` >> asm_rewrite_tac[]) >>
  `(Ti fn inst).inst_opcode <> INVOKE` by
    (qpat_assum `!a b p g n m f i s t. _ ==> _ /\ (_ = INVOKE <=> _)`
       (drule_all_then strip_assume_tac) >> simp[]) >>
  `!e. step_inst_base inst s <> Error e` by
    (fs[step_inst_non_invoke] >> Cases_on `step_inst_base inst s` >> fs[terminates_def]) >>
  qpat_x_assum `StepRel = _` kall_tac >> simp[step_inst_non_invoke] >>
  qpat_assum `!a b p g n m f i s t r. _ ==> StepRel _ _ _ _ _ _ _ _ _` irule >>
  metis_tac[]
QED

(* A nonterminator advances the two cursors in the same pair of blocks. *)
Triviality gen_round_block_advance:
  ~is_terminator inst.inst_opcode /\ ~is_terminator (Ti fn inst).inst_opcode /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  get_instruction (Tb fn bb) t.vs_inst_idx = SOME (Ti fn inst) /\
  step_inst fuel C inst s = OK se /\ step_inst fuel C' (Ti fn inst) t = OK te /\
  terminates (exec_block fuel C bb s) /\
  (!i. active_inst fn i (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
    ?G (tn:taint) (tg:taint). A (stk:call_frame list) (stk':call_frame list)
         (PG:(num # num) option list) (G:string |-> num # num) tn tg fn i
         (se with vs_inst_idx := SUC s.vs_inst_idx) (te with vs_inst_idx := SUC t.vs_inst_idx)) /\
  (!i u. get_instruction bb s.vs_inst_idx = SOME i /\ step_inst fuel C i s = OK u /\
    ~is_terminator i.inst_opcode ==> C = C ==>
    !stk stk' PG G tn tg fn i1 t1.
      lookup_block (u with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb (u with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx = SOME i1 /\
      A stk stk' PG G tn tg fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
      terminates (exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)) ==>
      BlockRel stk stk' PG fn (exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx))
        (exec_block fuel C' (Tb fn bb) t1)) ==>
  BlockRel stk stk' PG fn (exec_block fuel C bb s) (exec_block fuel C' (Tb fn bb) t)
Proof
  strip_tac >>
  qabbrev_tac `s1 = se with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `t1 = te with vs_inst_idx := SUC t.vs_inst_idx` >>
  `exec_block fuel C bb s = exec_block fuel C bb s1` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[Abbr `s1`]) >>
  `exec_block fuel C' (Tb fn bb) t = exec_block fuel C' (Tb fn bb) t1` by
    (CONV_TAC (LHS_CONV (ONCE_REWRITE_CONV [exec_block_def])) >> simp[Abbr `t1`]) >>
  Cases_on `get_instruction bb s1.vs_inst_idx`
  >- (qpat_assum `exec_block fuel C bb s = exec_block fuel C bb s1`
        (fn th => qpat_x_assum `terminates (exec_block fuel C bb s)`
           (mp_tac o REWRITE_RULE [th])) >> simp[Once exec_block_def, terminates_def]) >>
  rename1 `get_instruction bb s1.vs_inst_idx = SOME i1` >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb` by
    (`se.vs_current_bb = s.vs_current_bb` by
       metis_tac[venomInstProofsTheory.step_preserves_control_flow] >> simp[Abbr `s1`]) >>
  `active_inst fn i1 s1` by metis_tac[contextCodegenRelPropsTheory.lookup_instruction_active] >>
  qpat_assum `!i. active_inst fn i _ ==> _` (qspec_then `i1` mp_tac) >>
  impl_tac >- simp[Abbr `s1`] >> strip_tac >>
  qpat_assum `!i u. get_instruction bb s.vs_inst_idx = SOME i /\ _ ==> _`
    (qspecl_then [`inst`, `se`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
  rename1 `A stk stk' PG G1 tn1 tg1 fn i1 s1 _` >>
  disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G1`, `tn1`, `tg1`, `fn`, `i1`, `t1`] mp_tac) >>
  gvs[Abbr `s1`, Abbr `t1`]
QED

Triviality gen_round_block_ind_case:
  ^(bnorm ``StepRel = (^gen_step_result_g) Tf A TR /\
    BlockRel = (^gen_block_result_g) Tf A TR /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==>
       MEM fn C.ctx_functions /\ active_inst fn inst s /\
       t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx) /\
    (!fuel stk stk' PG G tn tg fn bb inst s t.
       A stk stk' PG G tn tg fn inst s t /\ X G tn fn inst s /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst /\ terminates (exec_block fuel C bb s) ==>
       BlockRel stk stk' PG fn (exec_block fuel C bb s) (exec_block fuel C' (Tb fn bb) t)) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s ==>
       (is_terminator (Ti fn inst).inst_opcode <=> is_terminator inst.inst_opcode) /\
       ((Ti fn inst).inst_opcode = INVOKE <=> inst.inst_opcode = INVOKE)) /\
    (!stk stk' PG G tn tg fn inst s t bb.
       A stk stk' PG G tn tg fn inst s t /\ ~X G tn fn inst s /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       get_instruction bb s.vs_inst_idx = SOME inst ==>
       get_instruction (Tb fn bb) s.vs_inst_idx = SOME (Ti fn inst)) ==>
    !fuel ctx bb s.
      (!i u. get_instruction bb s.vs_inst_idx = SOME i /\ step_inst fuel ctx i s = OK u /\
        ~is_terminator i.inst_opcode ==> ctx = C ==>
        !stk stk' PG G tn tg fn i1 t1.
          lookup_block (u with vs_inst_idx := SUC s.vs_inst_idx).vs_current_bb fn.fn_blocks = SOME bb /\
          get_instruction bb (u with vs_inst_idx := SUC s.vs_inst_idx).vs_inst_idx = SOME i1 /\
          A stk stk' PG G tn tg fn i1 (u with vs_inst_idx := SUC s.vs_inst_idx) t1 /\
          terminates (exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx)) ==>
          BlockRel stk stk' PG fn (exec_block fuel C bb (u with vs_inst_idx := SUC s.vs_inst_idx))
            (exec_block fuel C' (Tb fn bb) t1)) /\
      (!i. get_instruction bb s.vs_inst_idx = SOME i ==> ctx = C ==>
        !stk stk' PG G tn tg fn t.
          A stk stk' PG G tn tg fn i s t /\ ~X G tn fn i s /\ terminates (step_inst fuel C i s) ==>
          StepRel stk stk' PG fn i s t (step_inst fuel C i s) (step_inst fuel C' (Ti fn i) t)) ==>
      ctx = C ==> !stk stk' PG G tn tg fn inst t.
        lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\ get_instruction bb s.vs_inst_idx = SOME inst /\
        A stk stk' PG G tn tg fn inst s t /\ terminates (exec_block fuel C bb s) ==>
        BlockRel stk stk' PG fn (exec_block fuel C bb s) (exec_block fuel C' (Tb fn bb) t)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `X G tn fn inst s`
  >- (qpat_assum `!k a b p g n m f bb i s t. _ ==> BlockRel _ _ _ _ _ _`
        (drule_all_then ACCEPT_TAC)) >>
  qpat_assum `!a b p g n m f i s t. _ ==> MEM _ _ /\ _`
    (drule_then strip_assume_tac) >>
  qpat_assum `!a b p g n m f i s t. _ ==> _ /\ (_ = INVOKE <=> _)`
    (drule_all_then strip_assume_tac) >>
  `get_instruction (Tb fn bb) t.vs_inst_idx = SOME (Ti fn inst)` by
    (qpat_assum `!a b p g n m f i s t bb. _ ==> get_instruction _ _ = _`
       (drule_all_then assume_tac) >> simp[]) >>
  `terminates (step_inst fuel C inst s)` by
    (qpat_x_assum `terminates (exec_block fuel C bb s)`
       (mp_tac o ONCE_REWRITE_RULE [exec_block_def]) >>
     Cases_on `step_inst fuel C inst s` >> simp[terminates_def]) >>
  `StepRel stk stk' PG fn inst s t (step_inst fuel C inst s) (step_inst fuel C' (Ti fn inst) t)` by
    (qpat_assum `!i. get_instruction bb s.vs_inst_idx = SOME i ==> _`
       (drule_then mp_tac) >> simp_tac bool_ss [] >>
     disch_then irule >> metis_tac[]) >>
  qpat_x_assum `StepRel stk stk' PG fn inst s t _ _`
    (fn th => qpat_x_assum `StepRel = _`
      (mp_tac o BETA_RULE o C PURE_REWRITE_RULE th o single)) >>
  Cases_on `step_inst fuel C inst s`
  >- (Cases_on `is_terminator inst.inst_opcode`
      >- (simp_tac (srw_ss()) [] >> simp[] >> strip_tac >>
          once_rewrite_tac[exec_block_def] >> gvs[]) >>
      qpat_x_assum `BlockRel = _` kall_tac >> simp[] >> strip_tac >>
      rename1 `step_inst fuel C inst s = OK se` >>
      rename1 `step_inst fuel C' (Ti fn inst) t = OK te` >>
      irule gen_round_block_advance >> rpt (first_assum (irule_at Any)) >>
      (metisTools.METIS_TAC [])) >>
  once_rewrite_tac[exec_block_def] >> simp[]
  >- (strip_tac >> qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >> gvs[])
  >- (strip_tac >> qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

(* A terminating run has matched block entry, including both PHI evaluations. *)
Triviality gen_round_run_entry:
  ^(bnorm ``B = (^gen_block_pair_g) Tf A /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==>
       MEM fn C.ctx_functions /\ active_inst fn inst s /\
       t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx) /\
    (!fn lbl bb. MEM fn C.ctx_functions /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
       lookup_block lbl (Tf fn).fn_blocks = SOME (Tb fn bb)) /\
    wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks (SUC k) C fn s) ==>
    ?bb inst G tn tg sp tp.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb (Tf fn).fn_blocks = SOME (Tb fn bb) /\
      eval_phis s bb.bb_instructions = OK sp /\ eval_phis t (Tb fn bb).bb_instructions = OK tp /\
      get_instruction bb (phi_prefix_length bb.bb_instructions) = SOME inst /\
      A stk stk' PG G tn tg fn inst
        (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)
        (tp with vs_inst_idx := phi_prefix_length (Tb fn bb).bb_instructions)``)
Proof
  strip_tac >>
  drule_then strip_assume_tac frameContinuationReplayTheory.frame_continuation_enters >>
  rename1 `enters_block fn s s1` >>
  drule_all_then strip_assume_tac o1LowerDloadEntryFetchTheory.ld_wf_enters_block_fetch >>
  rename1 `get_instruction bb s1.vs_inst_idx = SOME inst` >>
  qpat_assum `B stk stk' PG fn s t`
    (fn th => qpat_assum `B = _`
      (mp_tac o Q.SPECL [`s1`, `inst`] o BETA_RULE o C PURE_REWRITE_RULE th o single)) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  rename1 `A stk stk' PG G tn tg fn inst s1 t1` >>
  qpat_assum `!a b p g n m f i s t. _ ==> MEM _ _ /\ _`
    (drule_then strip_assume_tac) >>
  `s1.vs_current_bb = s.vs_current_bb /\ t1.vs_current_bb = t.vs_current_bb` by
    metis_tac[ptrDisciplineControlTheory.enters_block_current_bb] >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  `lookup_block t.vs_current_bb (Tf fn).fn_blocks = SOME (Tb fn bb)` by metis_tac[] >>
  qpat_x_assum `enters_block fn s s1` (strip_assume_tac o SIMP_RULE (srw_ss()) [enters_block_def]) >>
  qpat_x_assum `enters_block (Tf fn) t t1` (strip_assume_tac o SIMP_RULE (srw_ss()) [enters_block_def]) >>
  `?sp. eval_phis s bb.bb_instructions = OK sp /\
        s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` by gvs[] >>
  rename1 `eval_phis s bb.bb_instructions = OK sp` >>
  `?tp. eval_phis t (Tb fn bb).bb_instructions = OK tp /\
        t1 = tp with vs_inst_idx := phi_prefix_length (Tb fn bb).bb_instructions` by
    (rename1 `eval_phis t tb.bb_instructions = OK tp0` >>
     `tb = Tb fn bb` by metis_tac[optionTheory.SOME_11] >>
     qexists_tac `tp0` >> simp[GSYM markerTheory.Abbrev_def] >> metis_tac[]) >>
  rename1 `eval_phis t (Tb fn bb).bb_instructions = OK tp` >>
  qexistsl_tac [`bb`, `inst`, `G`, `tn`, `tg`, `sp`, `tp`] >>
  qpat_x_assum `s1 = sp with vs_inst_idx := _` SUBST_ALL_TAC >>
  qpat_x_assum `t1 = tp with vs_inst_idx := _` SUBST_ALL_TAC >>
  gvs[]
QED

(* A related block either finishes both runs or supplies the next block pair. *)
Triviality gen_round_run_finish:
  ^(bnorm ``B = (^gen_block_pair_g) Tf A /\
    BlockRel = (^gen_block_result_g) Tf A TR /\ RunRel = (^gen_run_result_g) A TR /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    run_blocks (SUC k) C fn s = block_run k C fn bb s1 /\
    run_blocks (SUC k) C' (Tf fn) t = block_run k C' (Tf fn) (Tb fn bb) t1 /\
    BlockRel stk stk' PG fn (exec_block k C bb s1) (exec_block k C' (Tb fn bb) t1) /\
    (!se te. exec_block k C bb s1 = OK se /\ ~se.vs_halted /\ B stk stk' PG fn se te ==>
       RunRel stk stk' PG fn (run_blocks k C fn se) (run_blocks k C' (Tf fn) te)) ==>
    RunRel stk stk' PG fn (run_blocks (SUC k) C fn s) (run_blocks (SUC k) C' (Tf fn) t)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `run_blocks (SUC k) C fn s = _` SUBST1_TAC >>
  qpat_x_assum `run_blocks (SUC k) C' (Tf fn) t = _` SUBST1_TAC >>
  rewrite_tac[block_run_def] >>
  qpat_x_assum `BlockRel stk stk' PG fn _ _`
    (fn th => qpat_x_assum `BlockRel = _`
      (mp_tac o BETA_RULE o C PURE_REWRITE_RULE th o single)) >>
  Cases_on `exec_block k C bb s1`
  >- (simp_tac (srw_ss()) [] >> strip_tac >>
      rename1 `exec_block k C bb s1 = OK se` >>
      rename1 `exec_block k C' (Tb fn bb) t1 = OK te` >>
      `B stk stk' PG fn se te` by
        (qpat_assum `B = _` (fn th => PURE_REWRITE_TAC [th]) >> BETA_TAC >>
         first_assum ACCEPT_TAC) >>
      qpat_x_assum `RunRel = _` kall_tac >> qpat_x_assum `B = _` kall_tac >>
      simp[] >> metis_tac[]) >>
  simp[]
  >- (strip_tac >> qpat_assum `!s r'. TR (Halt s) r' ==> _` drule >> strip_tac >> gvs[])
  >- (strip_tac >> qpat_assum `!a s r'. TR (Abort a s) r' ==> _` drule >> strip_tac >> gvs[]) >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Triviality gen_round_run_ind_case:
  ^(bnorm ``B = (^gen_block_pair_g) Tf A /\
    BlockRel = (^gen_block_result_g) Tf A TR /\ RunRel = (^gen_run_result_g) A TR /\
    (!s r'. TR (Halt s) r' ==> ?t. r' = Halt t) /\
    (!a s r'. TR (Abort a s) r' ==> ?a' t. r' = Abort a' t) /\
    (!stk stk' PG G tn tg fn inst s t.
       A stk stk' PG G tn tg fn inst s t ==>
       MEM fn C.ctx_functions /\ active_inst fn inst s /\
       t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx) /\
    (!fn lbl bb. MEM fn C.ctx_functions /\ lookup_block lbl fn.fn_blocks = SOME bb ==>
       lookup_block lbl (Tf fn).fn_blocks = SOME (Tb fn bb)) ==>
    !fuel ctx fn s.
      (!k bb sp se. fuel = SUC k /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        eval_phis s bb.bb_instructions = OK sp /\
        exec_block k ctx bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) = OK se /\
        ~se.vs_halted ==> ctx = C ==> !stk stk' PG t.
          wf_function fn /\ B stk stk' PG fn se t /\ terminates (run_blocks k C fn se) ==>
          RunRel stk stk' PG fn (run_blocks k C fn se) (run_blocks k C' (Tf fn) t)) /\
      (!k bb sp. fuel = SUC k /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        eval_phis s bb.bb_instructions = OK sp ==> ctx = C ==> !stk stk' PG G tn tg fn1 inst t.
          lookup_block (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_current_bb
            fn1.fn_blocks = SOME bb /\
          get_instruction bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions).vs_inst_idx = SOME inst /\
          A stk stk' PG G tn tg fn1 inst (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions) t /\
          terminates (exec_block k C bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions)) ==>
          BlockRel stk stk' PG fn1 (exec_block k C bb (sp with vs_inst_idx := phi_prefix_length bb.bb_instructions))
            (exec_block k C' (Tb fn1 bb) t)) ==>
      ctx = C ==> !stk stk' PG t.
        wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
        RunRel stk stk' PG fn (run_blocks fuel C fn s) (run_blocks fuel C' (Tf fn) t)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt gen_tac >> strip_tac >> disch_then SUBST_ALL_TAC >> rpt gen_tac >> strip_tac >>
  Cases_on `fuel` >- fs[Once run_blocks_def, terminates_def] >>
  rename1 `run_blocks (SUC k) C fn s` >>
  mp_tac gen_round_run_entry >> impl_tac >- asm_rewrite_tac[] >>
  disch_then (qx_choose_then `bb` (qx_choose_then `inst` (qx_choose_then `G`
    (qx_choose_then `tn` (qx_choose_then `tg` (qx_choose_then `sp`
      (qx_choose_then `tp` strip_assume_tac))))))) >>
  qabbrev_tac `s1 = sp with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  qabbrev_tac `t1 = tp with vs_inst_idx := phi_prefix_length (Tb fn bb).bb_instructions` >>
  `run_blocks (SUC k) C fn s = block_run k C fn bb s1` by
    simp[Abbr `s1`, run_blocks_block_run] >>
  `run_blocks (SUC k) C' (Tf fn) t = block_run k C' (Tf fn) (Tb fn bb) t1` by
    simp[Abbr `t1`, run_blocks_block_run] >>
  `terminates (exec_block k C bb s1)` by
    (qpat_x_assum `terminates (run_blocks (SUC k) C fn s)` mp_tac >>
     Cases_on `exec_block k C bb s1` >> simp[block_run_def, terminates_def]) >>
  `lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
   get_instruction bb s1.vs_inst_idx = SOME inst` by
    (qpat_assum `eval_phis s bb.bb_instructions = OK sp`
       (assume_tac o MATCH_MP venomExecProofsTheory.eval_phis_preserves_current_bb) >> simp[Abbr `s1`]) >>
  `BlockRel stk stk' PG fn (exec_block k C bb s1) (exec_block k C' (Tb fn bb) t1)` by
    (qpat_assum `!m bb1 p. _ ==> C = C ==> _` (qspecl_then [`k`, `bb`, `sp`] mp_tac) >>
     impl_tac >- asm_rewrite_tac[] >> simp_tac bool_ss [] >>
     qpat_assum `Abbrev (s1 = _)` (SUBST1_TAC o SYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
     disch_then irule >> metis_tac[]) >>
  mp_tac (Q.INST [`s1` |-> `s1`, `t1` |-> `t1`] gen_round_run_finish) >>
  impl_tac
  >- (rpt (conj_tac >- first_assum ACCEPT_TAC) >> rpt gen_tac >> strip_tac >>
      qpat_assum `!m bb1 p q. _ ==> C = C ==> _` (qspecl_then [`k`, `bb`, `sp`, `se`] mp_tac) >>
      impl_tac >- simp[GSYM markerTheory.Abbrev_def] >> simp_tac bool_ss [] >>
      disch_then irule >> fs[block_run_def]) >>
  disch_then ACCEPT_TAC
QED

(* The landed dse_round_skeleton's statement, generalized in place. *)
Theorem dse_round_skeleton_gen:
  ^(bnorm gen_round_skeleton_statement)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  ho_match_mp_tac run_defs_ind >> rpt conj_tac
  >- (mp_tac gen_round_step_ind_case >> (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC)
  >- (mp_tac gen_round_block_ind_case >> (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC) >>
  mp_tac gen_round_run_ind_case >> (impl_tac >- asm_rewrite_tac[]) >> disch_then ACCEPT_TAC
QED

(* The dead-store instance: Tf, Tb, Ti the dead-store transform, X the
   decode stop; FR stays a parameter.  The coherence hypotheses are
   lookup_function_map's premise, lookup_block_dse_single_pass,
   dse_inst_is_terminator, dse_inst's INVOKE case and get_instruction_dse. *)
fun param name =
  valOf (List.find (fn v => fst (dest_var v) = name)
           (free_vars gen_round_skeleton_statement))

val dse_instance_statement =
  let
    val (h, c) = dest_imp (subst
      [param "Tf" |-> ``\fn. dse_single_pass (ids fn) sp fn``,
       param "Tb" |-> ``\fn:ir_function. block_map_transform (dse_inst (ids fn) sp)``,
       param "Ti" |-> ``\fn:ir_function. dse_inst (ids fn) sp``,
       param "X" |-> ``\G tn fn (inst:instruction) s. decode_stop G tn fn s``]
      gen_round_skeleton_statement)
    val hs = strip_conj h
  in
    mk_imp (list_mk_conj (List.take (hs, length hs - 5)), c)
  end

val _ =
  if List.exists (fn v => mem (fst (dest_var v)) ["Tf", "Tb", "Ti", "X"])
       (free_vars dse_instance_statement)
  then raise Fail "dead-store instance left a parameter free" else ()

Theorem dse_round_skeleton_dse_instance:
  ^(bnorm dse_instance_statement)
Proof
  disch_then (fn hyps => map_every assume_tac (CONJUNCTS hyps)) >>
  mp_tac dse_round_skeleton >>
  (impl_tac >-
   (rpt (conj_tac >- first_assum ACCEPT_TAC) >> rpt gen_tac >> strip_tac >>
    qpat_assum `!stk stk' PG G tn tg func inst st tt nm ops callee args cs. _ ==> _`
      (drule_all_then strip_assume_tac) >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    rename1 `B (sf::stk) (tf::stk') params callee cs ct` >>
    qexistsl_tac [`sf`, `tf`, `params`, `ct`] >>
    rpt (conj_tac >- first_assum ACCEPT_TAC) >>
    rpt gen_tac >> strip_tac >>
    rename1 `step_inst_base ri rs = IntRet ret se` >>
    `rs = se` by
      (qpat_assum `ri.inst_opcode = RET` (fn op_eq =>
         qpat_assum `step_inst_base ri rs = IntRet ret se`
           (mp_tac o SIMP_RULE (srw_ss()) [op_eq, step_inst_base_opcode_eqs, AllCaseEqs()])) >>
       rpt strip_tac >> simp[]) >>
    `LIST_REL (FR se) (sf::stk) (tf::stk')` by
      (qpat_assum `!a b p g n m func ins st tt. _ ==> LIST_REL _ _ _`
         (drule_then mp_tac) >> simp[]) >>
    qpat_assum `!ret se te u. _ ==> _` irule >>
    qexists_tac `se` >> asm_rewrite_tac[] >>
    rename1 `A (sf::stk) (tf::stk') params gg nn mm callee ri rs tt` >>
    qexistsl_tac [`gg`, `nn`, `mm`, `ri`, `rs`, `tt`] >> asm_rewrite_tac[])) >>
  disch_then ACCEPT_TAC
QED

(* The Mem2Var instance.  Tf, Tb, Ti: Mem2Var's rewrite, the supply
   threading left as the free maps fsup and isup (the supply changes
   only the inst_id of the store a promoted RETURN gains); Tb is Tf's own
   block, so the inserted store's id is the target's.  X: the decode
   stops and the revert-forward points, so the step and INVOKE clauses, and
   with them m2v_saved_access_disjoint, are never asked at a revert-forward
   state; ~X supplies that statement's premise ~in_revert_forward fn s.
   in_revert_forward holds only at a pair's two endpoints (the
   RETURNDATACOPY at i and the REVERT at j), not at the ASSIGNs between:
   the block clause at i relates the whole suffix at once, and neither
   enters_block nor a return lands between i and j, so the instance never
   asks the statement at an intervening ASSIGN although its hypotheses
   hold there.  X also holds at a promoted RETURN (Ti gives its inserted
   MSTORE), so outside X Mem2Var is one-for-one and leaves INVOKE and RET
   unchanged.  The coherence hypotheses are kept, Mem2Var's own and owed. *)
val m2v_Tf = ``\fn. FST (m2v_transform_function_supply_raw (fsup fn) fn)``
val m2v_Tb = ``\fn:ir_function bb.
  case lookup_block bb.bb_label (^m2v_Tf fn).fn_blocks of SOME b => b | NONE => bb``
val m2v_Ti = ``\fn:ir_function i.
  HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i))``
val m2v_X = ``\G tn fn (inst:instruction) s.
  decode_stop G tn fn s \/ in_revert_forward fn s \/
  (inst.inst_opcode = RETURN /\ ^m2v_Ti fn inst <> inst)``

val m2v_instance_statement =
  subst [param "Tf" |-> m2v_Tf, param "Tb" |-> m2v_Tb,
         param "Ti" |-> m2v_Ti, param "X" |-> m2v_X]
    gen_round_skeleton_statement

Theorem dse_round_skeleton_m2v_instance:
  ^(bnorm m2v_instance_statement)
Proof
  MATCH_ACCEPT_TAC (CONV_RULE (REDEPTH_CONV BETA_CONV)
    (INST [param "Tf" |-> m2v_Tf, param "Tb" |-> m2v_Tb,
           param "Ti" |-> m2v_Ti, param "X" |-> m2v_X] dse_round_skeleton_gen))
QED

(* Mem2Var's state relation, ONE name: the skeleton's taint_agree whole
   (shared state, frame fields, variables up to their taint, memory with
   the tainted bytes and X exempt), with Mem2Var's fresh variables dropped
   from the target, which the source never binds (R14 at 8). *)
val m2v_taint_rel = ``\dyn D X tn fn (s:venom_state) (t:venom_state).
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))``

(* X: the promoted bytes of the current frame and of every saved frame. *)
val m2v_promoted_bytes = ``\fn (s:venom_state) (stk:call_frame list).
  {i | in_promoted_region fn s i \/
       EXISTS (\f. in_promoted_region f.cf_fn f.cf_state i) stk}``

(* Mem2Var's frame relation A, in the dead-store instance's form: the
   source point reachable while no decode stop; the saved frames related
   as dse_saved_frames_agree relates them, under m2v_taint_rel at their
   saved taint; at the current frame m2v_taint_rel at the run's taint
   (taint_agree's memory clause asks untainted bytes below the ALLOCA
   frontier or dynamic ones; a fresh unpromoted allocation's bytes are
   tainted by the ALLOCA step, mem_taint's new_site_bytes, the exemption
   taint_agree_alloca_fresh uses; a returned callee's promoted bytes lie at
   or above the resumed frontier, frame lemmas, and with a DALLOCA in the
   context below vs_initial_fmp, allocas_below_fmp from the ambient
   src_inv_of, so neither disjunct asks them).
   The bound promoted variables: the landed m2v_pvars_set at the target
   state and the current position (size 32), and each one holds its
   alloca's current source word up to the tainted bytes, for the current
   frame and for every saved frame (the per-frame invariant, here because
   it reads the current taint; the instance's FR is trivial).  Byte b of a
   word is memory byte addr + b (mload and mstore are big-endian).  tg is
   left free as in the keyed dead-store pair. *)
val m2v_pvar_word = ``\tn (s:venom_state) (fn0:ir_function) (s0:venom_state) (t0:venom_state).
  !ao pvar addr.
    MEM (ao,pvar,32) (m2v_promo_list fn0) /\ lookup_var ao s0 = SOME addr /\
    IS_SOME (lookup_var pvar t0) ==>
    ?w. lookup_var pvar t0 = SOME w /\
        word_agree_except {b | w2n addr + b IN tn.t_mem} (mload (w2n addr) s) w``

(* ===== The target-indexed Mem2Var pair =====
   One relation for the run stage (the skeleton's A) and for the taint
   lemma's hypotheses (the driver's B).  It constrains the target taint tg:
   - memory taint below the source's outside the promoted bytes, variable
     taint below the source's on every non-fresh variable, storage,
     transient and immutable taint below;
   - a fresh entry for a promoted variable pvar is below the source's
     memory taint of the promoted word: op_taint tg (Var pvar) is inside
     mem_word_taint tn.t_mem addr, addr the alloca's address;
   and relates each saved frame's target variable taint the same way (equal
   saved cf_tvar maps fail: the target's fresh entries break them at INVOKE
   entry).  Fresh variables carry no provenance in a saved target frame.  The
   memory inclusion is asked inside taint_agree's window only: a returned
   callee's promoted bytes lie outside it. *)
val m2v_var_below = ``\(fn0:ir_function) (tg:taint) (tn:taint).
  !v. v NOTIN m2v_fresh_vars fn0 ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)``

val m2v_pvar_taint = ``\(tg:taint) (tn:taint) (fn0:ir_function) (s0:venom_state).
  !ao pvar addr.
    MEM (ao,pvar,32) (m2v_promo_list fn0) /\ lookup_var ao s0 = SOME addr ==>
    op_taint tg (Var pvar) SUBSET mem_word_taint tn.t_mem (w2n addr)``

fun m2v_pair_at retaint = bnorm ``\vs C D
    stk stk' (PG:(num # num) option list) G tn (tg:taint) fn (inst:instruction) s t.
  frame_reachable_while ^retaint (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  LIST_REL (\f g.
    g.cf_fn = ^m2v_Tf f.cf_fn /\ g.cf_inst = f.cf_inst /\
    g.cf_params = f.cf_params /\
    (!v. FLOOKUP g.cf_prov v =
         if v IN m2v_fresh_vars f.cf_fn then NONE else FLOOKUP f.cf_prov v) /\
    (?saved saved_tg.
       ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk)
         saved f.cf_fn f.cf_state g.cf_state /\
       saved.t_var = f.cf_tvar /\ saved_tg.t_var = g.cf_tvar /\
       ^m2v_var_below f.cf_fn saved_tg saved /\
       ^m2v_pvar_taint saved_tg tn f.cf_fn f.cf_state) /\
    (!bb. lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb ==>
         m2v_pvars_set f.cf_fn bb f.cf_state.vs_inst_idx g.cf_state) /\
    ^m2v_pvar_word tn s f.cf_fn f.cf_state g.cf_state) stk stk' /\
  ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk) tn fn s t /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb s.vs_inst_idx t) /\
  allocas_non_overlapping s /\
  (!ao pvar sz ai.
     MEM (ao,pvar,sz) (m2v_promo_list fn) /\
     MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao] ==>
     !addr. lookup_var ao s = SOME addr ==>
       FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr, sz)) /\
  ^m2v_pvar_word tn s fn s t /\
  (!b. b IN tg.t_mem /\
       (b < s.vs_alloca_next \/
        (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b)) ==>
       b IN tn.t_mem \/ b IN ^m2v_promoted_bytes fn s stk) /\
  ^m2v_var_below fn tg tn /\
  tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
  tg.t_imm SUBSET tn.t_imm /\
  ^m2v_pvar_taint tg tn fn s``

val m2v_pair = m2v_pair_at boolSyntax.F

(* The instance's FR: trivial, its content is in A above. *)
val m2v_FR = ``\(s:venom_state) (f:call_frame) (g:call_frame). T``

(* The instance's result relation: dead_result_rel D, and at a revert the
   same return data, the clause the run-stage form's revert conjunct
   reads.  Not the landed function theorem's lift_result (m2v_public_rel
   fn) (m2v_public_rel fn) revert_equiv: that one is indexed by the
   function and asks memory outside its promoted bytes at a halt. *)
val m2v_TR = ``\r r'. dead_result_rel D r r' /\
  !u. r = Abort Revert_abort u ==>
      ?u'. r' = Abort Revert_abort u' /\ u'.vs_returndata = u.vs_returndata``

fun m2v_block_rel_at retaint =
  ``(^gen_block_result_g) ^m2v_Tf (^(m2v_pair_at retaint) vs C D) ^m2v_TR``

val m2v_block_rel = m2v_block_rel_at boolSyntax.F

(* The instance's ambient hypotheses, as the dead-store instance takes them
   (o2DseKeyRound's dse_key_round_hyps): the run state and the previous
   stage's source invariant, whose ptr_discipline_of gives
   allocas_below_fmp along the run.  Every Mem2Var clause takes them: the
   two block clauses below and the step and INVOKE clauses the instance
   asks.  Supplier: src_inv_of F o2_ptr_ok D C vs is the output of the stage
   before position 8 (the walk's antecedent list, o2RunStagesScratch);
   The entry state obeys the initial-state, frame-pointer, and code-layout conditions. *)
fun m2v_ambient_at retaint = ``
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\ code_layout_valid vs /\
  dead_wf D /\ src_inv_of ^retaint o2_ptr_ok D C vs``

(* The hypotheses every Mem2Var obligation takes.  Promotion sizes: the
   stage step's success, as for the landed pass theorem (the checked
   transform answers NONE otherwise, mem2varCorrectness:815). *)
fun m2v_hyps_at retaint = ``
  ^(m2v_ambient_at retaint) /\ o1_ctx_shape_at ShapeO2 C /\
  EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
  EVERY m2v_promotable_wf C.ctx_functions /\
  EVERY m2v_return_size_bounded C.ctx_functions /\
  EVERY m2v_promo_sizes_bounded C.ctx_functions /\
  C' = C with ctx_functions := MAP ^m2v_Tf C.ctx_functions``

val m2v_hyps = m2v_hyps_at boolSyntax.F

(* The same with the entry safety asked before the n-th reading. *)
fun m2v_cut_hyps_at lower = subst
  [``src_inv_of F o2_ptr_ok D C vs`` |-> ``o2_safe_cut D ^lower n C vs``] m2v_hyps;
val m2v_cut_hyps = m2v_cut_hyps_at ``lo:num``;

fun m2v_block_clause_at retaint at = bnorm ``
  ^(m2v_hyps_at retaint) /\
  BlockRel = ^(m2v_block_rel_at retaint) ==>
  !fuel stk stk' PG G tn tg fn bb inst s t.
    ^(m2v_pair_at retaint) vs C D stk stk' PG G tn tg fn inst s t /\
    ^at /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME inst /\
    terminates (exec_block fuel C bb s) ==>
    BlockRel stk stk' PG fn (exec_block fuel C bb s)
      (exec_block fuel C' (^m2v_Tb fn bb) t)``

val m2v_block_clause = m2v_block_clause_at boolSyntax.F

(* The block clause at a revert-forward point, where the landed
   dead-store instance used its step clause. *)
Theorem m2v_revert_forward_block_clause:
  ^(m2v_block_clause ``in_revert_forward fn s``)
Proof
  cheat
QED

(* The block clause at a decode stop, the first disjunct of m2v_X. *)
Theorem m2v_decode_stop_block_clause:
  ^(m2v_block_clause ``decode_stop G tn fn s``)
Proof
  cheat
QED

(* The skeleton's other obligations at the Mem2Var instance, each its
   hypothesis of gen_round_skeleton_statement with Tf, Tb, Ti, X, A, FR and
   TR instantiated and the relation names unfolded. *)
fun m2v_skeleton_hyps_at retaint =
  let
    val full = subst
      [param "Tf" |-> m2v_Tf, param "Tb" |-> m2v_Tb, param "Ti" |-> m2v_Ti,
       param "X" |-> m2v_X, param "A" |-> ``^(m2v_pair_at retaint) vs C D``,
       param "FR" |-> m2v_FR, param "TR" |-> m2v_TR]
      gen_round_skeleton_statement
    val hs = strip_conj (fst (dest_imp full))
    val _ = if length hs = 17 then () else raise Fail "skeleton hypotheses moved"
    val eqs = List.map (fn h => let val (l, r) = dest_eq h in l |-> r end)
                (List.take (List.drop (hs, 1), 4))
  in
    List.map (fn h => bnorm ``^(m2v_hyps_at retaint) ==> ^(subst eqs h)``) (List.drop (hs, 5))
  end

fun m2v_obligation_at retaint k = List.nth (m2v_skeleton_hyps_at retaint, k)

val m2v_obligation = m2v_obligation_at boolSyntax.F

(* Bind the mode outside the other theorem parameters. *)
val m2v_mode = ``b:bool``

fun m2v_close_mode tm =
  let val vars = List.filter (fn v => not (aconv v m2v_mode)) (free_vars tm)
  in list_mk_forall (m2v_mode :: vars, tm) end

(* Specialize for the existing F-mode callers. *)
fun m2v_at_false th = SPEC_ALL (SPEC boolSyntax.F th)

(* The result relation's two shapes, A's coherence, and the trivial FR. *)
Theorem m2v_relation_shapes:
  ^(m2v_close_mode (list_mk_conj (map (m2v_obligation_at m2v_mode) [0, 1, 2, 3])))
Proof
  rpt gen_tac >> conj_tac
  >- (rpt strip_tac >> Cases_on `r'` >> fs[dead_result_rel_def]) >>
  conj_tac
  >- (rpt strip_tac >> Cases_on `r'` >> fs[dead_result_rel_def]) >>
  conj_tac
  >- (rpt strip_tac >> drule_then assume_tac frame_reachable_while_unrestricted
      >- metis_tac[frame_reachable_functions_member]
      >- (qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _ _` mp_tac >>
          simp[Once frame_reachable_cases] >> metis_tac[])
      >> drule taint_agree_frame >> simp[venom_state_component_equality]) >>
  rpt strip_tac >> simp[LIST_REL_EL_EQN] >> metis_tac[LIST_REL_LENGTH]
QED

(* Held with m2v_decode_stop_block_clause. *)
Theorem m2v_decode_stop_coherence:
  ^(m2v_obligation 11)
Proof
  cheat
QED

(* m2v_reachable_same_after_assigns (mem2varRevertForward) with calls:
   ASSIGN copies resolved back through the current block's prefix give
   equal operand values at a reachable point. *)
Theorem m2v_reachable_same_after_assigns_calls:
  o1_ctx_shape_at ShapeO2 C /\
  frame_reachable_while F Q vs C stk PG G tn fn inst s /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
  eval_operand p s = eval_operand q s
Proof
  strip_tac >> drule frame_reachable_while_unrestricted >>
  disch_then (strip_assume_tac o MATCH_MP frame_alias_reachable_invariant) >>
  `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  fs[wf_function_def]
QED

Triviality m2v_eval_restricted:
  (!v. oper = Var v ==> v NOTIN fresh) ==>
  eval_operand oper (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) =
  eval_operand oper s
Proof
  Cases_on `oper` >> simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]
QED

Triviality m2v_fresh_update_restricted:
  v IN fresh ==>
  (update_var v w s) with vs_vars :=
      DRESTRICT (update_var v w s).vs_vars (COMPL fresh) =
  s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)
Proof
  simp[update_var_def, GSYM fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
       EXTENSION, FAPPLY_FUPDATE_THM] >>
  metis_tac[]
QED

Triviality m2v_mstore_taint:
  inst.inst_opcode = MSTORE /\ inst.inst_outputs = [] /\
  inst.inst_operands = [Var ao; value] /\ lookup_var ao s = SOME a /\
  eval_operand value s = SOME w ==>
  step_taint inst s (mstore (w2n a) w s) tn =
  tn with t_mem :=
    (tn.t_mem DIFF {i | w2n a <= i /\ i < w2n a + 32}) UNION
    {w2n a + k | k IN op_taint tn value}
Proof
  strip_tac >>
  simp[step_taint_def, mem_taint_def, store_taint_def, imm_taint_def,
       adopt_reset_def, new_site_bytes_def, set_var_taint_def,
       step_writes_def, source_memory_write_ranges_def, written_taint_def,
       range_bytes_def, fixed_source_write_range_def, eval_operand_def,
       mstore_def, FLOOKUP_DEF, SF CONJ_ss, DRESTRICT_UNIV, taint_component_equality,
       arithmeticTheory.ADD_COMM]
QED

Triviality m2v_hidden_mstore:
  !a w mask. taint_agree dyn D X tn s t /\
  (!i. a <= i /\ i < a + 32 ==> i IN X) ==>
  taint_agree dyn D X
    (tn with t_mem :=
       (tn.t_mem DIFF {i | a <= i /\ i < a + 32}) UNION
       {a + k | k IN mask})
    (mstore a w s) t
Proof
  rpt strip_tac >>
  qmatch_goalsub_abbrev_tac `tn with t_mem := M` >>
  `taint_agree dyn D X (tn with t_mem := M)
    (s with vs_memory := (mstore a w s).vs_memory)
    (t with vs_memory := t.vs_memory)` suffices_by simp[mstore_def] >>
  irule taint_agree_memory_update >>
  qpat_assum `taint_agree _ _ _ _ _ _` (irule_at Any) >>
  rpt strip_tac >>
  `~(a <= i /\ i < a + 32)` by metis_tac[] >>
  `i NOTIN tn.t_mem` by gvs[Abbr `M`] >>
  simp[ld_mstore_bytes] >>
  irule taint_agree_memory >> metis_tac[]
QED

Triviality m2v_mstore_other_word_mask:
  !a b M mask x y.
    regions_disjoint (a,32) (b,32) /\
    word_agree_except {j | b + j IN M} x y ==>
    word_agree_except
      {j | b + j IN ((M DIFF {i | a <= i /\ i < a + 32}) UNION
                     {a + k | k IN mask})} x y
Proof
  rw[word_agree_except_def] >>
  first_x_assum irule >> simp[] >>
  fs[regions_disjoint_def] >> decide_tac
QED

Triviality m2v_mstore_pvar_word:
  !mask.
  ^(bnorm ``^m2v_pvar_word tn s fn s t``) /\
  lookup_var ao s = SOME a /\ word_agree_except mask x y /\
  (!ao' pvar' addr.
      MEM (ao',pvar',32) (m2v_promo_list fn) /\ lookup_var ao' s = SOME addr ==>
      if pvar' = pvar then ao' = ao
      else regions_disjoint (w2n a,32) (w2n addr,32)) ==>
  ^(bnorm ``^m2v_pvar_word
    (tn with t_mem :=
      (tn.t_mem DIFF {i | w2n (a:bytes32) <= i /\ i < w2n a + 32}) UNION
      {w2n a + k | k IN mask})
    (mstore (w2n a) x s) fn (mstore (w2n a) x s) (update_var pvar y t)``)
Proof
  strip_tac >> simp[mstore_preserves, lookup_var_update] >> rpt strip_tac >>
  first_x_assum drule_all >> IF_CASES_TAC >> strip_tac >> gvs[]
  >- (simp[mload_mstore_same_proof, word_agree_except_def] >>
      rpt strip_tac >>
      fs[word_agree_except_def] >> first_x_assum irule >>
      simp[] >> metis_tac[]) >>
  drule mload_mstore_disjoint_proof >> simp[] >> strip_tac >>
  qpat_x_assum `!v p addr. _ ==> ?w. _`
    (qspecl_then [`ao'`, `pvar'`, `addr`] mp_tac) >> simp[] >>
  rpt strip_tac >> qexists_tac `w` >> simp[] >>
  qspecl_then [`w2n a`, `w2n addr`, `tn.t_mem`, `mask`,
               `mload (w2n addr) s`, `w`] mp_tac m2v_mstore_other_word_mask >>
  simp[]
QED

Triviality m2v_store_dispatch:
  inst.inst_opcode = MSTORE /\
  (HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst))).inst_opcode = ASSIGN ==>
  ?ao pvar value.
    MEM (ao,pvar,32) (m2v_promo_list fn) /\
    inst.inst_operands = [Var ao; value] /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst) =
      [inst with <| inst_opcode := ASSIGN; inst_operands := [value];
                    inst_outputs := [pvar] |>] /\
    m2v_rewrite_inst fn inst =
      [inst with <| inst_opcode := ASSIGN; inst_operands := [value];
                    inst_outputs := [pvar] |>]
Proof
  simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >> strip_tac >>
  Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands)
    (m2v_promo_list fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME entry` >> PairCases_on `entry` >>
  drule FIND_MEM >> strip_tac >>
  Cases_on `entry2 = 32` >> gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  namedCases_on `inst.inst_operands` ["", "off rest"] >> gvs[] >>
  namedCases_on `rest` ["", "value tail"] >> gvs[] >>
  Cases_on `tail` >> gvs[] >>
  Cases_on `off = Var entry0` >> gvs[] >>
  metis_tac[]
QED

Triviality m2v_store_steps:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  (!v. value = Var v ==> v NOTIN fresh) /\
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  step_inst_base inst s = r /\ (!e. r <> Error e) ==>
  ?a x y. lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
    r = OK (mstore (w2n a) x s) /\
    word_agree_except (op_taint tn value) x y /\
    step_inst_base (inst with <|inst_opcode := ASSIGN;
      inst_operands := [value]; inst_outputs := [pvar]|>) t =
      OK (update_var pvar y t)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def, AllCaseEqs()] >>
  drule_all taint_agree_operand_value >> strip_tac >>
  drule m2v_eval_restricted >>
  disch_then (qspec_then `t` assume_tac) >> gvs[] >>
  metis_tac[]
QED

Triviality m2v_scan_fresh_prefix:
  !insts cnt promos fresh.
    (!v. v IN fresh ==> isPREFIX "alloca_" v) ==>
    !v. v IN SND (SND (FOLDL (m2v_scan_step dfg) (cnt,promos,fresh) insts)) ==>
    isPREFIX "alloca_" v
Proof
  Induct >> simp[] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `m2v_scan_step dfg (cnt,promos,fresh) h` >>
  rename1 `m2v_scan_step _ _ _ = (c, rest)` >> PairCases_on `rest` >>
  first_x_assum (qspecl_then [`c`, `rest0`, `rest1`] mp_tac) >> simp[] >>
  impl_tac >- (rpt strip_tac >>
    gvs[m2v_scan_step_def, AllCaseEqs(), m2v_fresh_var_def,
        stringTheory.STRCAT_def, rich_listTheory.IS_PREFIX_APPEND]) >>
  simp[]
QED

Triviality m2v_row8_source_facts:
  o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions ==>
  !fn. MEM fn C.ctx_functions ==>
    wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn
Proof
  simp[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM,
       o2_fn_row_djmp_inv_def, o2_fn_row_def, wf_ssa_def] >>
  rpt strip_tac >>
  fs[m2v_fresh_names_disjoint_def, m2v_fresh_vars_def, m2v_scan_def] >>
  rpt strip_tac >>
  `isPREFIX "alloca_" v` by
    (mp_tac (Q.SPECL [`FILTER (\i. i.inst_opcode = ALLOCA) (fn_insts fn)`,
                     `0`, `[]`, `{}`]
       (Q.INST [`dfg` |-> `dfg_build_function fn`] m2v_scan_fresh_prefix)) >>
     simp[] >> disch_then (qspec_then `v` mp_tac) >> simp[]) >>
  `MEM v (fn_ir_vars fn)` by
    (fs[fn_ir_vars_member, inst_uses_def, MEM_operand_vars_eq_Var] >>
     metis_tac[venomFnInstsProofsTheory.mem_fn_insts_blocks_rev, fn_insts_def]) >>
  fs[] >> metis_tac[]
QED

Triviality m2v_promo_store_regions:
  wf_function fn /\ ssa_form fn /\ allocas_non_overlapping s /\
  MEM (ao,pvar,32) (m2v_promo_list fn) /\ lookup_var ao s = SOME a /\
  (!root p sz ai.
     MEM (root,p,sz) (m2v_promo_list fn) /\ MEM ai (fn_insts fn) /\
     ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [root] ==>
     !addr. lookup_var root s = SOME addr ==>
       FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n addr,sz)) ==>
  (!i. w2n a <= i /\ i < w2n a + 32 ==> in_promoted_region fn s i) /\
  (!root p addr. MEM (root,p,32) (m2v_promo_list fn) /\
       lookup_var root s = SOME addr ==>
       if p = pvar then root = ao
       else regions_disjoint (w2n a,32) (w2n addr,32))
Proof
  strip_tac >>
  qpat_assum `MEM (ao,pvar,32) _`
    (strip_assume_tac o MATCH_MP m2v_promo_list_inst_in_promoted_ids) >>
  rename1 `ai.inst_id IN m2v_promoted_ids fn` >>
  `FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n a,32)` by metis_tac[] >>
  conj_tac >- (simp[in_promoted_region_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> IF_CASES_TAC
  >- metis_tac[m2v_promo_list_pvar_unique, pairTheory.PAIR_EQ] >>
  `ao <> root` by metis_tac[m2v_promo_list_ao_unique, pairTheory.PAIR_EQ] >>
  qpat_assum `MEM (root,p,32) _`
    (strip_assume_tac o MATCH_MP m2v_promo_list_inst_in_promoted_ids) >>
  rename1 `aj.inst_outputs = [root]` >>
  `ai.inst_id <> aj.inst_id` by
    (strip_tac >> `ai = aj` by metis_tac[wf_fn_inst_id_inj] >> gvs[]) >>
  `FLOOKUP s.vs_allocas aj.inst_id = SOME (w2n addr,32)` by metis_tac[] >>
  fs[allocas_non_overlapping_def, regions_disjoint_def] >> metis_tac[]
QED

val m2v_src_ok_back = ``!u v:venom_state.
  LENGTH v.vs_gas_readings <= LENGTH u.vs_gas_readings /\ src_ok v ==> src_ok u``;







Triviality m2v_mstore_base_provenance:
  access_ok lo G fn inst s /\ ~in_revert_forward fn s /\ lo <= w2n a /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  lookup_var ao s = SOME a /\ eval_operand value s = SOME x ==>
  ?b sz. FLOOKUP G ao = SOME (b,sz) /\ b <= w2n a /\ w2n a + 32 <= b + sz
Proof
  strip_tac >>
  fs[access_ok_def, source_memory_write_ranges_def, fixed_source_write_range_def,
     eval_operand_def, mem_write_ops_def] >>
  qpat_x_assum `!off len. MEM (off,len) _ /\ _ ==> _`
    (qspecl_then [`w2n a`, `32`] mp_tac) >>
  simp[]
QED

Triviality m2v_store_saved_regions:
  ^(bnorm m2v_hyps) /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
  FLOOKUP s.vs_allocas aid = SOME (w2n a,32) ==>
  !f root p addr.
    MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
    lookup_var root f.cf_state = SOME addr ==>
    regions_disjoint (w2n a,32) (w2n addr,32)
Proof
  strip_tac >>
  `!f. MEM f C.ctx_functions ==> wf_function f /\ ssa_form f` by
    metis_tac[m2v_row8_source_facts] >>
  `EVERY wf_function C.ctx_functions` by metis_tac[EVERY_MEM] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule_all frame_reachable_saved_raw >> strip_tac >>
  qpat_assum `src_inv_of F _ _ _ _` (assume_tac o REWRITE_RULE [src_inv_of_def]) >>
  pop_assum strip_assume_tac >> fs[] >>
  `ptr_run_ok F lo C vs` by metis_tac[ptr_discipline_of_run_ok] >>
  fs[ptr_run_ok_def] >> res_tac >> fs[ptr_state_ok_def, allocas_from_def] >>
  `lo <= w2n a` by metis_tac[] >>
  drule_all m2v_mstore_base_provenance >> strip_tac >>
  rpt strip_tac >>
  `alloca_bridge f.cf_fn f.cf_state` by
    (fs[EVERY_MEM] >> metis_tac[m2v_raw_alloca_bridge]) >>
  drule m2v_promo_list_inst_in_promoted_ids >> strip_tac >>
  rename1 `ai.inst_id IN m2v_promoted_ids f.cf_fn` >>
  `FLOOKUP f.cf_state.vs_allocas ai.inst_id = SOME (w2n addr,32)` by
    metis_tac[alloca_bridge_entry] >>
  drule_all m2v_saved_promoted_no_escape >>
  simp[regions_disjoint_def] >> strip_tac >>
  `w2n addr + 32 <= b \/ b + sz <= w2n addr` by metis_tac[] >>
  decide_tac
QED

Theorem m2v_store_saved_regions_upto:
  ^(bnorm m2v_cut_hyps) /\ gas_cut n vs s /\
  frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s /\
  ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
  lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
  FLOOKUP s.vs_allocas aid = SOME (w2n a,32) ==>
  !f root p addr.
    MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
    lookup_var root f.cf_state = SOME addr ==>
    regions_disjoint (w2n a,32) (w2n addr,32)
Proof
  cheat
QED

Triviality m2v_store_saved_word:
  !a x tn s fn0 sf tf mask.
  ^(bnorm ``^m2v_pvar_word tn s fn0 sf tf``) /\
  (!root p addr. MEM (root,p,32) (m2v_promo_list fn0) /\
       lookup_var root sf = SOME addr ==>
       regions_disjoint (a,32) (w2n addr,32)) ==>
  ^(bnorm ``^m2v_pvar_word
    (tn with t_mem := (tn.t_mem DIFF {i | a <= i /\ i < a + 32}) UNION
                       {a + k | k IN mask})
    (mstore a x s) fn0 sf tf``)
Proof
  rpt strip_tac >>
  `regions_disjoint (a,32) (w2n addr,32)` by metis_tac[] >>
  `mload (w2n addr) (mstore a x s) = mload (w2n addr) s` by
    metis_tac[mload_mstore_disjoint_proof] >>
  simp[] >>
  qpat_x_assum `!ao p addr. _ ==> ?w. _`
    (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[] >>
  strip_tac >> qexists_tac `w` >> simp[] >>
  qspecl_then [`a`, `w2n addr`, `tn.t_mem`, `mask`,
               `mload (w2n addr) s`, `w`] mp_tac m2v_mstore_other_word_mask >>
  simp[]
QED

Triviality m2v_next_slots:
  wf_function fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn /\
  active_inst fn inst s /\
  active_inst fn next (s with vs_inst_idx := SUC s.vs_inst_idx) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        m2v_pvars_set fn bb s.vs_inst_idx t) /\
  step_inst_base (HD (m2v_rewrite_inst fn inst)) t = OK t' /\
  (HD (m2v_rewrite_inst fn inst)).inst_opcode <> INVOKE ==>
  !bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
       m2v_pvars_set fn bb (SUC s.vs_inst_idx)
         (t' with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  strip_tac >> rpt strip_tac >>
  fs[active_inst_def, wf_function_def, fn_labels_def] >>
  `bb' = bb /\ bb'' = bb` by metis_tac[MEM_lookup_block, optionTheory.SOME_11] >>
  gvs[] >> irule m2v_pvars_set_update_idx >>
  irule m2v_pvars_set_after_dispatch >>
  simp[wf_function_def, fn_labels_def] >>
  qexistsl_tac [`ARB:venom_context`, `0`, `t`] >>
  simp[step_inst_non_invoke]
QED

fun m2v_rewritten_step_case opcode =
  let
    val (outer, quantified) = dest_imp (m2v_obligation 4)
    val (vars, implication) = strip_forall quantified
    val (hyps, result) = dest_imp implication
    val kind = bnorm ``inst.inst_opcode = ^opcode /\
      (^m2v_Ti fn inst).inst_opcode = ASSIGN``
  in
    mk_imp (outer, list_mk_forall (vars, mk_imp (mk_conj (hyps,kind), result)))
  end

Triviality m2v_load_dispatch:
  inst.inst_opcode = MLOAD /\
  (HD (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst))).inst_opcode = ASSIGN ==>
  ?ao pvar.
    MEM (ao,pvar,32) (m2v_promo_list fn) /\
    inst.inst_operands = [Var ao] /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su inst) =
      [inst with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>] /\
    m2v_rewrite_inst fn inst =
      [inst with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>]
Proof
  simp[m2v_rewrite_inst_supply_def, m2v_rewrite_inst_def] >> strip_tac >>
  Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands)
    (m2v_promo_list fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME entry` >> PairCases_on `entry` >>
  drule FIND_MEM >> strip_tac >>
  Cases_on `entry2 = 32` >> gvs[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  namedCases_on `inst.inst_operands` ["", "off tail"] >> gvs[] >>
  Cases_on `tail` >> gvs[] >>
  Cases_on `off = Var entry0` >> gvs[] >> metis_tac[]
QED

Triviality m2v_load_slot_bound:
  wf_function fn /\ m2v_promotable_wf fn /\ active_inst fn inst s /\
  inst.inst_opcode = MLOAD /\ inst.inst_operands = [Var ao] /\
  MEM (ao,pvar,32) (m2v_promo_list fn) /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
         m2v_pvars_set fn bb s.vs_inst_idx t) ==>
  IS_SOME (lookup_var pvar t)
Proof
  strip_tac >>
  fs[active_inst_def, wf_function_def, fn_labels_def] >>
  irule m2v_pvars_set_use_is_some >> qexistsl_tac [`ao`, `bb`, `fn`, `s.vs_inst_idx`] >>
  simp[wf_function_def, fn_labels_def] >>
  metis_tac[MEM_lookup_block]
QED

Triviality m2v_mload_taint:
  inst.inst_opcode = MLOAD /\ inst.inst_outputs = [out] /\
  inst.inst_operands = [Var ao] /\ lookup_var ao s = SOME a ==>
  step_taint inst s (update_var out (mload (w2n a) s) s) tn =
    tn with t_var := set_var_taint tn.t_var [out] (mem_word_taint tn.t_mem (w2n a))
Proof
  strip_tac >>
  simp[step_taint_def, mem_taint_def, out_taint_def, store_taint_def,
       imm_taint_def, adopt_reset_def, new_site_bytes_def, update_var_def,
       step_writes_def, source_memory_write_ranges_def, written_taint_def,
       eval_operand_def, range_bytes_def, FLOOKUP_DEF, SF CONJ_ss,
       taint_component_equality]
QED

Triviality m2v_nonfresh_update_restricted:
  v NOTIN fresh ==>
  (update_var v w s) with vs_vars :=
      DRESTRICT (update_var v w s).vs_vars (COMPL fresh) =
  update_var v w (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh))
Proof
  simp[update_var_def, GSYM fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
       EXTENSION, FAPPLY_FUPDATE_THM] >>
  metis_tac[]
QED

Triviality m2v_load_steps:
  inst.inst_opcode = MLOAD /\ inst.inst_outputs = [out] /\
  inst.inst_operands = [Var ao] /\ MEM (ao,pvar,32) (m2v_promo_list fn) /\
  IS_SOME (lookup_var pvar t) /\ ^(bnorm ``^m2v_pvar_word tn s fn s t``) /\
  step_inst_base inst s = r /\ (!e. r <> Error e) ==>
  ?a y. lookup_var ao s = SOME a /\
    r = OK (update_var out (mload (w2n a) s) s) /\
    word_agree_except (mem_word_taint tn.t_mem (w2n a)) (mload (w2n a) s) y /\
    step_inst_base (inst with <|inst_opcode := ASSIGN;
        inst_operands := [Var pvar]|>) t = OK (update_var out y t)
Proof
  strip_tac >>
  gvs[step_inst_base_opcode_eqs, exec_read1_def, eval_operand_def, AllCaseEqs()] >>
  first_x_assum drule_all >> strip_tac >> gvs[] >>
  qexists_tac `w` >> fs[word_agree_except_def, mem_word_taint_def] >> metis_tac[]
QED

(* dse_round_context_lift (o2DseKeyRound), generalized over Tf in place. *)
Theorem dse_round_context_lift_gen:
  ^(bnorm ``C' = C with ctx_functions := MAP Tf C.ctx_functions /\
    (!fn. (Tf fn).fn_name = fn.fn_name) /\
    (!fn. fn_entry_label (Tf fn) = fn_entry_label fn) /\
    o1_ctx_shape_at ShapeO2 C /\
    RunRel = (^gen_run_result_g) A TR /\
    B = (^gen_block_pair_g) Tf A /\
    (!fuel ctx fn s. ctx = C ==> !stk stk' PG t.
      wf_function fn /\ B stk stk' PG fn s t /\ terminates (run_blocks fuel C fn s) ==>
      RunRel stk stk' PG fn (run_blocks fuel C fn s) (run_blocks fuel C' (Tf fn) t)) /\
    (!name fn lbl.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl ==>
      B [] [] [] fn (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)) ==>
    !fuel. terminates (run_context fuel C vs) ==>
      TR (run_context fuel C vs) (run_context fuel C' vs)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> gen_tac >> disch_tac >>
  `!ret se. run_context fuel C vs <> IntRet ret se` by
    (rpt gen_tac >> irule venomRetPropsTheory.run_context_not_int_ret >> rpt strip_tac >>
     `MEM fn C.ctx_functions /\ fn.fn_name = name` by
       metis_tac[lookup_function_MEM, ctxLookupAgreeHelpersTheory.lookup_function_selected_name] >>
     fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def, entry_fn_no_return_def] >>
     metis_tac[]) >>
  Cases_on `C.ctx_entry` >- gvs[run_context_def, terminates_def] >>
  rename1 `C.ctx_entry = SOME name` >>
  Cases_on `lookup_function name C.ctx_functions` >- gvs[run_context_def, terminates_def] >>
  rename1 `lookup_function name C.ctx_functions = SOME fn` >>
  Cases_on `fn_entry_label fn` >- gvs[run_context_def, run_function_def, terminates_def] >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `s0 = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `C'.ctx_entry = SOME name /\ lookup_function name C'.ctx_functions = SOME (Tf fn) /\
    fn_entry_label (Tf fn) = SOME lbl` by simp[lookup_function_map] >>
  `run_context fuel C vs = run_blocks fuel C fn s0` by
    simp[run_context_def, run_function_def, Abbr `s0`] >>
  `run_context fuel C' vs = run_blocks fuel C' (Tf fn) s0` by
    (qpat_x_assum `C' = _` kall_tac >> simp[run_context_def, run_function_def, Abbr `s0`]) >>
  `wf_function fn` by
    (qpat_assum `lookup_function name C.ctx_functions = SOME fn`
       (assume_tac o MATCH_MP (SPEC_ALL lookup_function_MEM)) >>
     fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def]) >>
  `B [] [] [] fn s0 s0` by
    (qpat_x_assum `!n f l. _ ==> B [] [] [] f _ _`
       (qspecl_then [`name`, `fn`, `lbl`] mp_tac) >>
     asm_rewrite_tac[] >> simp_tac bool_ss [Abbr `s0`]) >>
  qpat_x_assum `!fuel ctx fn s. ctx = C ==> _` (qspecl_then [`fuel`, `C`, `fn`, `s0`] mp_tac) >>
  simp_tac bool_ss [] >>
  disch_then (qspecl_then [`[]`, `[]`, `[]`, `s0`] mp_tac) >>
  impl_tac >- metis_tac[] >>
  qpat_assum `run_context fuel C vs = _` (SUBST1_TAC o SYM) >>
  qpat_assum `run_context fuel C' vs = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `RunRel = _` SUBST1_TAC >> BETA_TAC >>
  Cases_on `run_context fuel C vs` >> fs[terminates_def]
QED

(* The revert-forwarding window of m2v_pull's third disjunct: source and
   target stand after the RETURNDATACOPY of a revert forwarding and at or
   before its REVERT.  The saved frames keep only their memory-free
   fields; the states agree with every memory byte exempt; memory agrees
   on the bytes the REVERT reads, its operands resolved through the
   ASSIGNs still ahead, and those bytes are outside the target's memory
   taint. *)
val m2v_rf_frames = bnorm ``\(f:call_frame) (g:call_frame).
  g.cf_fn = ^m2v_Tf f.cf_fn /\ g.cf_inst = f.cf_inst /\
  g.cf_params = f.cf_params /\
  (!v. FLOOKUP g.cf_prov v =
       if v IN m2v_fresh_vars f.cf_fn then NONE else FLOOKUP f.cf_prov v)``

val m2v_rf = bnorm ``\C D (stk:call_frame list) (stk':call_frame list)
    tn (tg:taint) (fn:ir_function) (s:venom_state) (t:venom_state).
  ?bb i0 j0 rinst p rds a n.
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    revert_forward_pair bb i0 j0 /\
    i0 < s.vs_inst_idx /\ s.vs_inst_idx <= j0 /\
    LIST_REL ^m2v_rf_frames stk stk' /\
    ^m2v_taint_rel (ctx_has_dalloca C) D (UNIV:num set) tn fn s t /\
    ^m2v_var_below fn tg tn /\
    tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
    tg.t_imm SUBSET tn.t_imm /\
    get_instruction bb j0 = SOME rinst /\ rinst.inst_operands = [p; rds] /\
    eval_operand
      (resolve_block_assigns
         (REVERSE (TAKE (j0 - s.vs_inst_idx)
                        (DROP s.vs_inst_idx bb.bb_instructions))) p) s = SOME a /\
    eval_operand
      (resolve_block_assigns
         (REVERSE (TAKE (j0 - s.vs_inst_idx)
                        (DROP s.vs_inst_idx bb.bb_instructions))) rds) s = SOME n /\
    !k. k < w2n n ==>
        read_byte (w2n a + k) s.vs_memory = read_byte (w2n a + k) t.vs_memory /\
        w2n a + k NOTIN tg.t_mem``

Theorem rf_copy_step_target_taint:
  taint_agree dyn D X tn s (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_ok fn tn i s /\
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [dst; src; sz] /\
  j.inst_opcode = RETURNDATACOPY /\ j.inst_operands = i.inst_operands /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  step_inst_base j t = OK te /\
  eval_operand dst s = SOME a /\ eval_operand sz s = SOME n /\ k < w2n n ==>
  w2n a + k NOTIN (step_taint j t te tg).t_mem
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  `!oper. MEM oper i.inst_operands ==> eval_operand oper s = eval_operand oper t` by
    (rpt strip_tac >>
     `eval_operand oper s = eval_operand oper tr` by
       (irule taint_agree_operand_clean >> gvs[taint_ok_def] >> metis_tac[]) >>
     `!v. oper = Var v ==> v NOTIN fresh` by metis_tac[] >>
     fs[Abbr `tr`, m2v_eval_restricted]) >>
  `eval_operand dst t = SOME a /\ eval_operand sz t = SOME n` by gvs[] >>
  `?offset. eval_operand src t = SOME offset` by
    (Cases_on `eval_operand src t` >>
     gvs[step_inst_base_opcode_eqs, AllCaseEqs()]) >>
  fs[step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
     source_memory_write_ranges_def, sized_source_write_range_def, range_bytes_def]
QED

Theorem step_taint_assign_mem:
  j.inst_opcode = ASSIGN /\ step_inst_base j t = OK te ==>
  (step_taint j t te tg).t_mem = tg.t_mem
Proof
  strip_tac >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  simp[step_taint_def, mem_taint_def, new_site_bytes_def, update_var_def,
       step_writes_def, source_memory_write_ranges_def, written_taint_def,
       range_bytes_def, FLOOKUP_DEF, SF CONJ_ss]
QED

(* Inside the window nothing is a decode stop, so the decode-stop case of
   the pullback is vacuous there. *)
Theorem m2v_rf_not_decode_stop:
  ^m2v_rf C D stk stk' tn tg fn s t ==> ~decode_stop G tn fn s
Proof
  BETA_TAC >> strip_tac >>
  drule_all revert_forward_not_decode_prefix >> simp[decode_stop_def]
QED

Triviality m2v_inst_names_not_fresh:
  m2v_fresh_names_disjoint fn /\ lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME i ==>
  (!v. MEM v i.inst_outputs ==> v NOTIN m2v_fresh_vars fn) /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn)
Proof
  strip_tac >> imp_res_tac lookup_block_MEM >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by
    (qpat_x_assum `get_instruction bb k = SOME i` mp_tac >>
     simp[get_instruction_def]) >>
  `MEM i (fn_insts fn)` by
    (simp[fn_insts_def] >> irule mem_fn_insts_blocks >>
     qexists_tac `bb` >> simp[] >> metis_tac[EL_MEM]) >>
  fs[m2v_fresh_names_disjoint_def] >> metis_tac[]
QED

(* An ASSIGN between the copy and the REVERT keeps the window. *)
Theorem m2v_rf_assign_step:
  ^m2v_rf C D stk stk' tn tg fn s t /\
  fn_inst_wf fn /\ m2v_fresh_names_disjoint fn /\
  (!bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb ==>
        get_instruction bb s.vs_inst_idx = SOME i) /\
  i.inst_opcode = ASSIGN /\ j.inst_opcode = ASSIGN /\
  j.inst_operands = i.inst_operands /\ j.inst_outputs = i.inst_outputs /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  ^m2v_rf C D stk stk' (step_taint i s se tn) (step_taint j t te tg) fn
    (se with vs_inst_idx := SUC s.vs_inst_idx)
    (te with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
            m2v_inst_names_not_fresh) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!inst. MEM inst bb.bb_instructions ==> inst_wf inst` by
    (rpt strip_tac >> imp_res_tac lookup_block_MEM >>
     metis_tac[fn_inst_wf_def]) >>
  drule_all revert_forward_window_shape >> strip_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\
   EL s.vs_inst_idx bb.bb_instructions = i` by
    (qpat_x_assum `get_instruction bb s.vs_inst_idx = SOME i` mp_tac >>
     simp[get_instruction_def]) >>
  `s.vs_inst_idx < j0` by
    (CCONTR_TAC >> `s.vs_inst_idx = j0` by decide_tac >> gvs[]) >>
  mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `X` |-> `UNIV:num set`,
                  `fresh` |-> `m2v_fresh_vars fn`] rf_assign_step_state) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  mp_tac (Q.INST [`k` |-> `s.vs_inst_idx`] revert_forward_assign_step_eval) >>
  impl_tac >- simp[] >> strip_tac >>
  `!k. k < w2n n ==>
       read_byte (w2n a + k)
         (se with vs_inst_idx := SUC s.vs_inst_idx).vs_memory =
       read_byte (w2n a + k)
         (te with vs_inst_idx := SUC t.vs_inst_idx).vs_memory` by
    (qpat_assum `!k. k < w2n n ==> _` mp_tac >>
     asm_simp_tac (srw_ss()) []) >>
  `!k. k < w2n n ==> w2n a + k NOTIN (step_taint j t te tg).t_mem` by
    metis_tac[step_taint_assign_mem] >>
  MAP_EVERY qexists_tac [`bb`, `i0`, `j0`, `rinst`, `p`, `rds`, `a`, `n`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[eval_op_inst_idx]
QED

(* The RETURNDATACOPY of a revert forwarding takes the pair into the
   window: the bytes it wrote are the bytes the REVERT reads. *)
Theorem m2v_rf_copy_step:
  ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
  o1_ctx_shape_at ShapeO2 C /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  revert_forward_pair bb s.vs_inst_idx j0 /\
  get_instruction bb s.vs_inst_idx = SOME i /\ i.inst_outputs = [] /\
  taint_ok fn tn i s /\ m2v_fresh_names_disjoint fn /\
  j.inst_opcode = RETURNDATACOPY /\ j.inst_operands = i.inst_operands /\
  j.inst_outputs = [] /\
  step_inst_base i s = OK se /\ step_inst_base j t = OK te ==>
  ^m2v_rf C D stk stk' (step_taint i s se tn) (step_taint j t te tg) fn
    (se with vs_inst_idx := SUC s.vs_inst_idx)
    (te with vs_inst_idx := SUC t.vs_inst_idx)
Proof
  BETA_TAC >> strip_tac >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
            m2v_inst_names_not_fresh) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qpat_assum `revert_forward_pair _ _ _`
    (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  `inst1 = i` by
    (qpat_x_assum `get_instruction bb s.vs_inst_idx = SOME inst1` mp_tac >>
     simp[]) >>
  pop_assum SUBST_ALL_TAC >>
  `!x y. same_after_assigns
           (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) x y ==>
         eval_operand y s = eval_operand x s` by
    (rpt strip_tac >> irule EQ_SYM >>
     irule m2v_reachable_same_after_assigns_calls >>
     rpt (first_assum (irule_at Any))) >>
  res_tac >>
  `LIST_REL ^m2v_rf_frames stk stk'` by
    (qpat_x_assum `LIST_REL _ stk stk'` mp_tac >>
     match_mp_tac LIST_REL_mono >> simp[]) >>
  qspecl_then [`ctx_has_dalloca C`, `^m2v_promoted_bytes fn s stk`,
               `m2v_fresh_vars fn`, `p`, `rds`] mp_tac
    (Q.GENL [`dyn`, `X`, `fresh`, `dst`, `sz`]
       (INST_TYPE [alpha |-> ``:ir_function``] rf_copy_step_state)) >>
  BETA_TAC >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!k. k < w2n n ==>
       read_byte (w2n a + k)
         (se with vs_inst_idx := SUC s.vs_inst_idx).vs_memory =
       read_byte (w2n a + k)
         (te with vs_inst_idx := SUC t.vs_inst_idx).vs_memory` by
    (qpat_assum `!k. k < w2n n ==> _` mp_tac >>
     asm_simp_tac (srw_ss()) []) >>
  `!k. k < w2n n ==> w2n a + k NOTIN (step_taint j t te tg).t_mem` by
    metis_tac[rf_copy_step_target_taint] >>
  MAP_EVERY qexists_tac
    [`bb`, `s.vs_inst_idx`, `j0`, `inst2`, `p'`, `rds'`, `a`, `n`] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> simp[eval_op_inst_idx]
QED

(* The driver's B: a target point and the source point behind it.  The
   target's function is the source's rewritten, its parameters the
   source's, its provenance the source's on every non-fresh variable and
   none on a fresh one.  The target instruction is the rewrite up to its
   inst_id, which differs only at the store a promoted RETURN gains (Ti's
   supply is not the target function's).
   Either the target instruction is the rewrite of the source's (the
   inserted MSTORE at a promoted RETURN included: its head), or the target
   stands at a promoted RETURN after the inserted MSTORE while the source
   is still at that RETURN: the same source frame and point, the target
   state the MSTORE's step from a related state; or both stand after the
   RETURNDATACOPY of a revert forwarding and at or before its REVERT
   (revert_forward_pair, the predicate in_revert_forward is defined by).
   There m2v_pair is not asked: the states agree as m2v_taint_rel relates
   them with every memory byte exempt (X = UNIV), the saved frames keep
   only their memory-free fields, and memory agrees on the bytes the
   REVERT reads, its operands resolved through the ASSIGNs still ahead:
   by the pair those are the bytes the RETURNDATACOPY wrote.
   In every case the target's variable taint, current and saved, stays
   within a word, in dload_reachable_taint_bounds' form: at a kept ALLOCA
   of a promoted slot it bounds the fresh variable's taint by the new
   site's word. *)
fun m2v_pull_at retaint = bnorm ``\vs C D
    stk (PG:(num # num) option list) G tn fn (i:instruction) s
    stk' (PG':(num # num) option list) G' (tg:taint) fn' (j:instruction) t.
  fn' = ^m2v_Tf fn /\ PG' = PG /\
  (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) /\
  ((!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) /\
   (!cf. MEM cf stk' ==>
         !v m. FLOOKUP cf.cf_tvar v = SOME m ==> m SUBSET {k | k < 32})) /\
  ((j with inst_id := (^m2v_Ti fn i).inst_id = ^m2v_Ti fn i /\
    (j.inst_id <> (^m2v_Ti fn i).inst_id ==>
     i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    ^(m2v_pair_at retaint) vs C D stk stk' PG G tn tg fn i s t /\
    ~(?bb i0 j0. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
                 revert_forward_pair bb i0 j0 /\
                 i0 < s.vs_inst_idx /\ s.vs_inst_idx <= j0)) \/
   (i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i /\ j = i /\
    ?t0 tg0 te.
      ^(m2v_pair_at retaint) vs C D stk stk' PG G tn tg0 fn i s t0 /\
      step_inst_base (^m2v_Ti fn i) t0 = OK te /\
      t = te with vs_inst_idx := SUC t0.vs_inst_idx /\
      tg = step_taint (^m2v_Ti fn i) t0 te tg0) \/
   (j with inst_id := (^m2v_Ti fn i).inst_id = ^m2v_Ti fn i /\
    ^m2v_rf C D stk stk' tn tg fn s t))``

val m2v_pull = m2v_pull_at boolSyntax.F

val m2v_Q = ``\G tn fn (inst:instruction) s. ~decode_stop G tn fn s``

val m2v_R = ``pullback_at F ^m2v_Q vs C (^m2v_pull vs C D)``

(* pullback_cases F Q vs C' R, its five rows. *)
val m2v_pull_rows =
  let
    val tm = ``pullback_cases F ^m2v_Q vs C' ^m2v_R``
    val rows = strip_conj (rhs (concl (REWRITE_CONV
                 [pullback_cases_def, pullback_return_case_def] tm)))
    val _ = if length rows = 5 then () else raise Fail "pullback rows moved"
  in
    List.map (fn r => bnorm ``^m2v_hyps ==> ^r``) rows
  end

fun m2v_pull_row k = List.nth (m2v_pull_rows, k)

(* The five rows before the n-th reading: a target point is asked for its
   source point only under the filter, and the two have read the same.  The
   equal readings at the m2v_rf arm are part of each row and are admitted with
   it. *)
val m2v_cut_R = bnorm ``\stk' PG' G' tg fn' j (t:venom_state).
  gas_cut n vs t ==>
  pullback_at F ^m2v_Q vs C
    (\stk PG G tn fn i (s:venom_state) stk' PG' G' tg fn' j (t:venom_state).
       ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
       s.vs_gas_readings = t.vs_gas_readings)
    stk' PG' G' tg fn' j t``

val m2v_pull_cut_rows =
  let
    val tm = ``pullback_cases F ^m2v_Q vs C' ^m2v_cut_R``
    val rows = strip_conj (rhs (concl (REWRITE_CONV
                 [pullback_cases_def, pullback_return_case_def] tm)))
    val _ = if length rows = 5 then () else raise Fail "pullback rows moved"
  in
    List.map (fn r => bnorm ``^m2v_cut_hyps ==> ^r``) rows
  end

fun m2v_pull_cut_row k = List.nth (m2v_pull_cut_rows, k)

Theorem m2v_rewrite_supply_cursor:
  ^(bnorm ``!fn su1 su2 i.
    (?j. FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su1 i) = [j] /\
         FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su2 i) = [j] /\
         (i.inst_opcode = RETURN ==> j = i)) \/
    (?j1 j2. FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su1 i) = [j1;i] /\
             FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su2 i) = [j2;i] /\
             j1 with inst_id := j2.inst_id = j2 /\
             i.inst_opcode = RETURN /\ j1.inst_opcode = MSTORE /\
             j2.inst_outputs = [])``)
Proof
  rpt gen_tac >> simp[m2v_rewrite_inst_supply_def] >>
  CASE_TAC >- simp[] >> PairCases_on `x` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def])
QED

Triviality m2v_rewrite_supply_drop:
  !xs k fn su.
    k < LENGTH xs /\ EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k xs) ==>
    ?su0. DROP k (FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su xs)) =
          FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su0 (DROP k xs))
Proof
  Induct >> simp[] >> rpt gen_tac >> Cases_on `k` >> simp[]
  >- (qexists_tac `su` >> simp[]) >>
  strip_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su h` >>
  rename1 `_ = (out,su1)` >>
  qspecl_then [`fn`, `su`, `su`, `h`] strip_assume_tac m2v_rewrite_supply_cursor >>
  gvs[m2v_rewrite_insts_supply_def, is_terminator_def] >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su1 xs` >>
  gvs[] >> first_x_assum (qspecl_then [`n`, `fn`, `su1`] mp_tac) >> simp[]
QED

Theorem m2v_lookup_supply_block:
  !bbs fn su lbl bb.
    lookup_block lbl bbs = SOME bb ==>
    ?sb. lookup_block lbl
           (FST (m2v_rewrite_blocks_supply (m2v_promo_list fn) su bbs)) =
         SOME (bb with bb_instructions :=
           FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions))
Proof
  Induct >> simp[lookup_block_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) su1 bbs` >>
  Cases_on `h.bb_label = lbl` >>
  gvs[m2v_rewrite_blocks_supply_def, FIND_thm]
  >- (strip_tac >> gvs[] >> qexists_tac `su` >> simp[]) >>
  first_x_assum (qspecl_then [`fn`, `su1`, `lbl`, `bb`] mp_tac) >> simp[lookup_block_def]
QED

Theorem m2v_supply_block_labels:
  !bbs ps su.
    MAP (\bb. bb.bb_label) (FST (m2v_rewrite_blocks_supply ps su bbs)) =
    MAP (\bb. bb.bb_label) bbs
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_insts_supply ps su h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply ps su1 bbs` >> gvs[] >>
  first_x_assum (qspecl_then [`ps`, `su1`] mp_tac) >> simp[]
QED

Triviality m2v_supply_block_cursor:
  ^(bnorm ``bb_well_formed bb /\ get_instruction bb k = SOME i ==>
    ?j.
      get_instruction (bb with bb_instructions :=
        FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su bb.bb_instructions)) k = SOME j /\
      j with inst_id := (^m2v_Ti fn i).inst_id = ^m2v_Ti fn i /\
      (j.inst_id <> (^m2v_Ti fn i).inst_id ==>
       i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
      (i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i ==>
       (^m2v_Ti fn i).inst_opcode = MSTORE /\ (^m2v_Ti fn i).inst_outputs = [] /\
       get_instruction (bb with bb_instructions :=
         FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su bb.bb_instructions))
         (SUC k) = SOME i)``)
Proof
  simp[get_instruction_def] >> strip_tac >>
  `k < LENGTH bb.bb_instructions /\ EL k bb.bb_instructions = i` by gvs[AllCaseEqs()] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (TAKE k bb.bb_instructions)` by
    (simp[EVERY_EL, EL_TAKE] >> rpt strip_tac >> fs[bb_well_formed_def] >>
     res_tac >> decide_tac) >>
  drule_all_then (qspecl_then [`fn`, `su`] strip_assume_tac) m2v_rewrite_supply_drop >>
  `DROP k bb.bb_instructions = i :: DROP (SUC k) bb.bb_instructions` by
    simp[DROP_CONS_EL] >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su0 i` >>
  rename1 `_ = (out,su_next)` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su_next (DROP (SUC k) bb.bb_instructions)` >>
  qspecl_then [`fn`, `su0`, `isup fn i`, `i`] strip_assume_tac m2v_rewrite_supply_cursor >>
  gvs[m2v_rewrite_insts_supply_def] >>
  qpat_assum `DROP k (FST (m2v_rewrite_insts_supply _ _ _)) = _`
    (fn th => mp_tac (AP_TERM ``oEL 0 : instruction list -> instruction option`` th) >>
              mp_tac (AP_TERM ``oEL 1 : instruction list -> instruction option`` th)) >>
  simp[oEL_DROP, oEL_def, GSYM arithmeticTheory.ADD1] >>
  strip_tac >> strip_tac >> gvs[oEL_THM, AllCaseEqs()] >>
  qpat_assum `(_ with inst_id := _) = _`
    (mp_tac o AP_TERM ``\i:instruction. i.inst_opcode``) >>
  simp[] >> rpt strip_tac >> gvs[]
QED

Triviality m2v_active_supply_cursor:
  ^(bnorm ``wf_function fn /\ active_inst fn i s /\
    t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx /\
    active_inst (^m2v_Tf fn) j t ==>
    (j with inst_id := (^m2v_Ti fn i).inst_id = ^m2v_Ti fn i) /\
    (j.inst_id <> (^m2v_Ti fn i).inst_id ==>
      i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    (i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i ==>
      (^m2v_Ti fn i).inst_opcode = MSTORE /\ (^m2v_Ti fn i).inst_outputs = [] /\
      !u j1. u.vs_current_bb = t.vs_current_bb /\ u.vs_inst_idx = SUC t.vs_inst_idx /\
             active_inst (^m2v_Tf fn) j1 u ==> j1 = i)``)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup (fn:ir_function)) fn.fn_blocks` >>
  rename1 `_ = (bbs,supply)` >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) bbs)` by
    (mp_tac (Q.SPECL [`(fn:ir_function).fn_blocks`, `m2v_promo_list fn`, `fsup (fn:ir_function)`]
              m2v_supply_block_labels) >>
     fs[fn_labels_def]) >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac) m2v_lookup_supply_block >>
  gvs[m2v_transform_function_supply_raw_def] >>
  `ALL_DISTINCT (fn_labels (fn with fn_blocks := bbs))` by simp[fn_labels_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn` |-> `(fn:ir_function) with fn_blocks := bbs`,
             `inst` |-> `j:instruction`, `s` |-> `t:venom_state`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `su` |-> `sb`, `k` |-> `s.vs_inst_idx`]
    m2v_supply_block_cursor) >> simp[] >> strip_tac >>
  gvs[] >> rpt strip_tac >> gvs[] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn` |-> `(fn:ir_function) with fn_blocks := bbs`,
             `inst` |-> `j1:instruction`, `s` |-> `u:venom_state`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  gvs[]
QED

Triviality m2v_store_step_taint_id:
  j.inst_opcode = MSTORE ==>
  step_taint (j with inst_id := id) t te tg = step_taint j t te tg
Proof
  simp[step_taint_def, mem_taint_def, step_writes_def,
       source_memory_write_ranges_def, fixed_source_write_range_def,
       written_taint_def, adopt_reset_def, out_taint_def, store_taint_def, imm_taint_def]
QED

Triviality m2v_step_taint_bound:
  (!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) ==>
  !v m. FLOOKUP (step_taint j t te tg).t_var v = SOME m ==> m SUBSET {k | k < 32}
Proof
  strip_tac >> simp[step_taint_def] >>
  match_mp_tac dload_set_var_taint_bound >>
  conj_tac >- first_assum ACCEPT_TAC >>
  irule dload_out_taint_bound >> first_assum ACCEPT_TAC
QED

Triviality m2v_pull_inserted_store:
  ^(bnorm ``wf_function fn /\ active_inst fn i s /\
    i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i /\
    active_inst (^m2v_Tf fn) j t /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) /\
    (!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) /\
    (!cf. MEM cf stk' ==> !v m. FLOOKUP cf.cf_tvar v = SOME m ==> m SUBSET {k | k < 32}) /\
    ~is_terminator j.inst_opcode /\ j.inst_opcode <> INVOKE /\
    step_inst fuel C' j t = OK te /\
    active_inst (^m2v_Tf fn) j1 (te with vs_inst_idx := SUC t.vs_inst_idx) ==>
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG (step_prov PG G' j te)
      (step_taint j t te tg) (^m2v_Tf fn) j1
      (te with vs_inst_idx := SUC t.vs_inst_idx)``)
Proof
  strip_tac >>
  drule taint_agree_frame >>
  disch_then (fn th =>
    mp_tac (Q.AP_TERM `\v:venom_state. v.vs_current_bb` th) >>
    mp_tac (Q.AP_TERM `\v:venom_state. v.vs_inst_idx` th)) >>
  simp[] >> strip_tac >> strip_tac >>
  mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `s` |-> `s`,
                 `t` |-> `t`, `j` |-> `j`] m2v_active_supply_cursor) >>
  impl_tac >- simp[] >> simp[] >> strip_tac >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  `j1 = i` by
    (qpat_assum `!u j1. _ ==> j1 = i`
       (qspecl_then [`te with vs_inst_idx := SUC t.vs_inst_idx`, `j1`] mp_tac) >>
     simp[]) >>
  qabbrev_tac `ji = ^(bnorm ``^m2v_Ti fn i``)` >>
  `j.inst_opcode = MSTORE /\ j.inst_outputs = []` by
    (qpat_assum `(_ with inst_id := _) = ji` (fn th =>
       mp_tac (Q.AP_TERM `\v:instruction. v.inst_opcode` th) >>
       mp_tac (Q.AP_TERM `\v:instruction. v.inst_outputs` th)) >> simp[]) >>
  `nonalloc_id_eq j ji` by
    (qpat_assum `(_ with inst_id := _) = ji` (SUBST1_TAC o SYM) >>
     simp[nonalloc_id_eq_def]) >>
  `step_inst_base ji t = OK te` by
    (`step_inst_base j t = OK te` by fs[step_inst_non_invoke] >>
     qpat_assum `nonalloc_id_eq j ji` (fn th =>
       mp_tac (MATCH_MP (Q.INST [`s` |-> `t:venom_state`] nonalloc_id_step_base) th)) >>
     simp[]) >>
  `step_taint ji t te tg = step_taint j t te tg` by
    (qpat_assum `(_ with inst_id := _) = ji` (SUBST1_TAC o SYM) >>
     simp[m2v_store_step_taint_id]) >>
  `step_prov PG G' j te = G'` by
    simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  conj_tac >- simp[] >>
  conj_tac
  >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  disj2_tac >> disj1_tac >> conj_tac >- simp[] >>
  MAP_EVERY qexists_tac [`t`, `tg`, `te`] >>
  PURE_ASM_REWRITE_TAC [AND_CLAUSES, REFL_CLAUSE] >>
  fs[arithmeticTheory.ADD_COMM] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      qpat_assum `!ao pvar addr. _ /\ _ /\ _ ==> ?w. _`
        (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[]) >>
  gen_tac >> strip_tac >>
  qpat_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >>
  simp[]
QED

Triviality m2v_active_supply_next:
  ^(bnorm ``wf_function fn /\ active_inst fn i s /\
    ~is_terminator i.inst_opcode /\
    u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = SUC s.vs_inst_idx /\
    v.vs_current_bb = u.vs_current_bb /\ v.vs_inst_idx = u.vs_inst_idx /\
    active_inst (^m2v_Tf fn) j v ==>
    ?i1. active_inst fn i1 u /\
      j with inst_id := (^m2v_Ti fn i1).inst_id = ^m2v_Ti fn i1 /\
      (j.inst_id <> (^m2v_Ti fn i1).inst_id ==>
        i1.inst_opcode = RETURN /\ ^m2v_Ti fn i1 <> i1)``)
Proof
  suspend "successor_cursor"
QED

Resume m2v_active_supply_next[successor_cursor]:
  strip_tac >>
  `?i1. active_inst fn i1 u` by
    (fs[active_inst_def] >>
     `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
     `SUC s.vs_inst_idx < LENGTH bb.bb_instructions` by
       (irule venomExecPropsTheory.non_terminator_not_last >> fs[]) >>
     qexists_tac `bb` >> simp[]) >>
  qexists_tac `i1` >> conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`i` |-> `i1:instruction`, `s` |-> `u:venom_state`,
                 `t` |-> `v:venom_state`] m2v_active_supply_cursor) >>
  simp[]
QED

Finalise m2v_active_supply_next[local]

Triviality m2v_alloca_taint_fields:
  i.inst_opcode = ALLOCA ==>
  (step_taint i s se tn).t_mem = tn.t_mem UNION new_site_bytes s se /\
  (step_taint i s se tn).t_var = set_var_taint tn.t_var i.inst_outputs {} /\
  (step_taint i s se tn).t_stor = tn.t_stor /\
  (step_taint i s se tn).t_trans = tn.t_trans /\
  (step_taint i s se tn).t_imm = tn.t_imm
Proof
  simp[step_taint_def, mem_taint_def, step_writes_def, source_memory_write_ranges_def,
       range_bytes_def, adopt_reset_def, store_taint_def, imm_taint_def] >>
  Cases_on `i.inst_operands` >> simp[written_taint_def, out_taint_def] >>
  Cases_on `t` >> simp[written_taint_def, out_taint_def]
  >- (Cases_on `eval_operand h s` >> simp[]) >>
  Cases_on `t'` >> simp[written_taint_def, out_taint_def]
  >- (Cases_on `eval_operand h s` >> simp[]) >>
  Cases_on `t` >> simp[]
QED

Triviality m2v_alloca_promoted_word_taint:
  wf_function fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\
  MEM (ao,pvar,32) (m2v_promo_list fn) /\ alloca_bridge fn s /\ alloca_bridge fn se /\
  step_inst_base i s = OK se /\ lookup_var ao se = SOME addr ==>
  lookup_var ao s = SOME addr \/
  mem_word_taint (step_taint i s se tn).t_mem (w2n addr) = {k | k < 32}
Proof
  strip_tac >>
  qpat_assum `MEM (ao,pvar,32) _` (strip_assume_tac o MATCH_MP m2v_promo_list_is_alloca) >>
  rename1 `ai.inst_outputs = [ao]` >>
  Cases_on `MEM ao i.inst_outputs`
  >- (`i = ai` by metis_tac[ssa_alloca_output_unique, MEM] >>
      Cases_on `FLOOKUP s.vs_allocas i.inst_id`
      >- (disj2_tac >>
          `FLOOKUP se.vs_allocas i.inst_id = SOME (w2n addr,32)` by
            metis_tac[alloca_bridge_entry] >>
          fs[m2v_alloca_taint_fields, mem_word_taint_def, new_site_bytes_def,
             EXTENSION, FLOOKUP_DEF] >>
          gen_tac >> eq_tac >> simp[] >> strip_tac >>
          disj2_tac >> disj1_tac >>
          qexistsl_tac [`i.inst_id`, `w2n addr`, `32`] >> simp[]) >>
      PairCases_on `x` >>
      `?old. lookup_var ao s = SOME old /\ w2n old = x0` by
        metis_tac[alloca_bridge_entry_sz] >>
      disj1_tac >>
      gvs[step_inst_base_opcode_eqs, exec_alloca_def, lookup_var_def, update_var_def,
          FLOOKUP_UPDATE, wordsTheory.n2w_w2n]) >>
  disj1_tac >>
  `step_inst 0 C i s = OK se` by simp[step_inst_non_invoke] >>
  drule_all step_inst_preserves_non_output >> simp[]
QED

Triviality m2v_alloca_project_step:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\
  i.inst_outputs = [out] /\ out NOTIN m2v_fresh_vars fn /\
  ^(bnorm ``^m2v_taint_rel dyn D X tn fn s t``) /\
  step_inst_base i t = OK te ==>
  ?se. step_inst_base i s = OK se /\
       ^(bnorm ``^m2v_taint_rel dyn D X (step_taint i s se tn) fn se te``)
Proof
  strip_tac >>
  drule taint_agree_allocation_fields >> simp[] >> strip_tac >>
  `?se. step_inst_base i s = OK se` by
    (simp[step_inst_base_opcode_eqs, exec_alloca_def] >>
     Cases_on `FLOOKUP t.vs_allocas i.inst_id` >> simp[] >>
     PairCases_on `x` >> simp[]) >>
  qexists_tac `se` >> simp[] >>
  drule_all taint_agree_alloca_step >> strip_tac >>
  `step_inst_base i (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))) =
   OK (te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn)))` by
    (gvs[step_inst_base_opcode_eqs, exec_alloca_def, AllCaseEqs(), update_var_def,
         GSYM finite_mapTheory.fmap_EQ_THM, DRESTRICT_DEF, FDOM_FUPDATE,
         FAPPLY_FUPDATE, EXTENSION, COND_RAND, DISJ_IMP_THM] >>
     rpt strip_tac >> gvs[]) >>
  gvs[]
QED

Triviality m2v_alloca_frame:
  i.inst_opcode = ALLOCA /\ i.inst_operands = [Lit sz] /\ i.inst_outputs = [out] /\
  step_inst_base i s = OK se ==>
  se.vs_memory = s.vs_memory /\ se.vs_initial_fmp = s.vs_initial_fmp /\
  (!aid site. FLOOKUP s.vs_allocas aid = SOME site ==>
              FLOOKUP se.vs_allocas aid = SOME site) /\
  (!b. s.vs_alloca_next <= b /\ b < se.vs_alloca_next ==>
       b IN new_site_bytes s se)
Proof
  strip_tac >> Cases_on `FLOOKUP s.vs_allocas i.inst_id`
  >- (gvs[step_inst_base_opcode_eqs, exec_alloca_def, update_var_def, FLOOKUP_UPDATE] >>
      conj_tac >- (rpt gen_tac >> IF_CASES_TAC >> gvs[]) >>
      simp[new_site_bytes_def, FLOOKUP_UPDATE, FLOOKUP_DEF] >>
      rpt strip_tac >>
      qexistsl_tac [`i.inst_id`, `s.vs_alloca_next`, `w2n sz`] >> fs[FLOOKUP_DEF]) >>
  PairCases_on `x` >> gvs[step_inst_base_opcode_eqs, exec_alloca_def, update_var_def]
QED

Triviality m2v_alloca_promoted_values:
  ^(bnorm ``wf_function fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\ i.inst_opcode = ALLOCA /\
    alloca_bridge fn s /\ alloca_bridge fn se /\ step_inst_base i s = OK se /\
    ^m2v_pvar_word tn s fn s t /\ ^m2v_pvar_taint tg tn fn s /\
    (!v m. FLOOKUP tg.t_var v = SOME m ==> m SUBSET {k | k < 32}) /\
    se.vs_memory = s.vs_memory /\
    (!pvar. pvar IN m2v_fresh_vars fn ==> lookup_var pvar te = lookup_var pvar t) /\
    (!pvar. pvar IN m2v_fresh_vars fn ==> op_taint (step_taint i t te tg) (Var pvar) =
                                         op_taint tg (Var pvar)) ==>
    ^m2v_pvar_word (step_taint i s se tn) se fn se te /\
    ^m2v_pvar_taint (step_taint i t te tg) (step_taint i s se tn) fn se``)
Proof
  strip_tac >>
  `!ao pvar addr. MEM (ao,pvar,32) (m2v_promo_list fn) /\ lookup_var ao se = SOME addr ==>
      lookup_var ao s = SOME addr \/
      mem_word_taint (step_taint i s se tn).t_mem (w2n addr) = {k | k < 32}` by
    (rpt strip_tac >> drule_all m2v_alloca_promoted_word_taint >>
     disch_then (qspec_then `tn` ACCEPT_TAC)) >>
  `!ao pvar. MEM (ao,pvar,32) (m2v_promo_list fn) ==> pvar IN m2v_fresh_vars fn` by
    metis_tac[m2v_promo_list_in_fresh_vars] >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      `lookup_var pvar te = lookup_var pvar t` by metis_tac[] >>
      first_x_assum (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[] >>
      strip_tac
      >- (qpat_assum `!ao pvar addr. _ ==> ?w. _`
            (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
          impl_tac >- fs[] >> strip_tac >> qexists_tac `w` >>
          `mload (w2n addr) se = mload (w2n addr) s` by simp[mload_def] >>
          fs[word_agree_except_def, m2v_alloca_taint_fields] >> metis_tac[]) >>
      Cases_on `lookup_var pvar t` >> fs[] >>
      fs[word_agree_except_def, mem_word_taint_def, EXTENSION] >>
      metis_tac[]) >>
  rpt gen_tac >> strip_tac >>
  `op_taint (step_taint i t te tg) (Var pvar) = op_taint tg (Var pvar)` by metis_tac[] >>
  qpat_assum `!ao pvar addr. _ ==> _ \/ _`
    (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >> simp[] >>
  strip_tac
  >- (qpat_assum `!ao pvar addr. _ ==> op_taint _ _ SUBSET _`
        (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
      simp[mem_word_taint_def, m2v_alloca_taint_fields, SUBSET_DEF]) >>
  simp[] >> irule dload_op_taint_bound >> first_assum ACCEPT_TAC
QED

Triviality m2v_supply_no_phis:
  !xs fn su.
    EVERY (\i. i.inst_opcode <> PHI) xs ==>
    EVERY (\i. i.inst_opcode <> PHI)
      (FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su xs))
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt strip_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su1 xs` >>
  simp[] >> conj_tac
  >- (fs[m2v_rewrite_inst_supply_def] >>
      Cases_on `FIND (\(ao,pvar,sz). MEM (Var ao) h.inst_operands) (m2v_promo_list fn)` >>
      gvs[] >>
      PairCases_on `x` >>
      qpat_x_assum `_ = (out,su1)` mp_tac >>
      simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
      rpt (CASE_TAC >> gvs[fresh_inst_id_def]) >> strip_tac >> gvs[]) >>
  qpat_assum `_ = (q,r)` (fn eq =>
    qpat_assum `!fn su. EVERY _ xs ==> _`
      (qspecl_then [`fn`, `su1`] (mp_tac o REWRITE_RULE [eq]))) >>
  simp[]
QED

Triviality m2v_supply_entry_blocks:
  ^(bnorm ``fn_entry_label fn = SOME lbl /\ first_block_no_phi fn ==>
    ?bb sb. lookup_block lbl fn.fn_blocks = SOME bb /\
      lookup_block lbl (^m2v_Tf fn).fn_blocks = SOME sb /\
      bb.bb_label = lbl /\
      EVERY (\i. i.inst_opcode <> PHI) bb.bb_instructions /\
      EVERY (\i. i.inst_opcode <> PHI) sb.bb_instructions``)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def, first_block_no_phi_def] >>
  strip_tac >> gvs[] >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) (fsup fn) h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) su1 t` >>
  fs[m2v_transform_function_supply_raw_def, m2v_rewrite_blocks_supply_def,
     lookup_block_def, FIND_thm] >>
  qspecl_then [`h.bb_instructions`, `fn`, `fsup fn`] mp_tac m2v_supply_no_phis >>
  simp[]
QED

Triviality m2v_supply_first_label:
  ^(bnorm ``fn_entry_label (^m2v_Tf fn) = fn_entry_label fn /\
    (^m2v_Tf fn).fn_name = fn.fn_name``)
Proof
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
  rename1 `_ = (out,su1)` >>
  simp[m2v_transform_function_supply_raw_def, fn_entry_label_def,
       entry_block_def] >>
  qspecl_then [`fn.fn_blocks`, `m2v_promo_list fn`, `fsup fn`]
    mp_tac m2v_supply_block_labels >>
  Cases_on `fn.fn_blocks` >> Cases_on `out` >> simp[]
QED

Triviality m2v_entry_promoted_unbound:
  fn_entry_label fn = SOME bb.bb_label ==> m2v_pvars_set fn bb 0 s
Proof
  strip_tac >> irule m2v_pvars_set_init >> rpt strip_tac >>
  first_x_assum (qspec_then `[bb.bb_label]` mp_tac) >>
  simp[is_fn_path_def]
QED

(* Row 1: the entry. *)
Theorem m2v_pull_entry:
  ^(m2v_pull_row 0)
Proof
  PURE_REWRITE_TAC [pullback_at_def] >> rpt strip_tac >>
  rename1 `C'.ctx_entry = SOME name` >>
  rename1 `lookup_function name C'.ctx_functions = SOME target` >>
  rename1 `fn_entry_label target = SOME lbl` >>
  rename1 `active_inst target j t` >>
  `lookup_function name C'.ctx_functions =
    OPTION_MAP (^(bnorm ``^m2v_Tf``)) (lookup_function name C.ctx_functions)` by
    (qpat_assum `C' = _` SUBST1_TAC >> simp[] >>
     qspecl_then [`name`, `C.ctx_functions`, `^(bnorm ``^m2v_Tf``)`]
       mp_tac lookup_function_map >> simp[m2v_supply_first_label]) >>
  Cases_on `lookup_function name C.ctx_functions` >> fs[] >>
  rename1 `lookup_function name C.ctx_functions = SOME source` >>
  `MEM source C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function source /\ first_block_no_phi source` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `fn_entry_label source = SOME lbl` by metis_tac[m2v_supply_first_label] >>
  mp_tac (Q.INST [`fn` |-> `source`, `fsup` |-> `fsup:ir_function -> ir_supply`]
    m2v_supply_entry_blocks) >> simp[] >> strip_tac >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  `t = s /\ enters_block source s s` by
    (gvs[enters_block_def, eval_phis_no_phis, no_phis_phi_prefix_length_zero, Abbr `s`]) >>
  `?i. active_inst source i s` by
    (`MEM bb source.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `bb_well_formed bb` by metis_tac[wf_function_def] >>
     qexists_tac `HD bb.bb_instructions` >>
     simp[active_inst_def, Abbr `s`] >> qexists_tac `bb` >>
     fs[bb_well_formed_def, LENGTH_NON_NIL, EL]) >>
  `frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C [] [] FEMPTY entry_taint source i s` by
    (irule frame_reachable_while_entry >> gvs[Abbr `s`] >>
     qexistsl_tac [`name`, `lbl`] >> simp[]) >>
  map_every qexists_tac [`[]`, `FEMPTY`, `entry_taint`, `source`, `i`, `s`] >>
  mp_tac (Q.INST [`fn` |-> `source`, `s` |-> `s`, `t` |-> `t`,
    `i` |-> `i`, `j` |-> `j`] m2v_active_supply_cursor) >>
  impl_tac >- gvs[] >> strip_tac >>
  `s.vs_vars = FEMPTY` by fs[Abbr `s`, o1_initial_state_ok_def] >>
  `s with vs_vars := FEMPTY = s` by simp[venom_state_component_equality] >>
  simp[entry_taint_def] >> disj1_tac >>
  gvs[Abbr `s`, o1_initial_state_ok_def,
      allocas_non_overlapping_empty, m2v_entry_promoted_unbound,
      taint_agree_def, o1LowerDloadSharedTheory.ld_shared_agree_refl, DRESTRICT_FEMPTY,
      entry_taint_def, lookup_var_def, op_taint_def, venom_state_component_equality]
QED

(* Before the n-th reading. *)
Theorem m2v_pull_entry_upto:
  ^(m2v_pull_cut_row 0)
Proof
  cheat
QED

(* The source guard from the target's: a decode stop of the source is one of
   the target at the related point.  Asked where the source instruction is a
   decode opcode (MLOAD, ILOAD, SHA3, a pure decode opcode, ASSERT, NOP);
   elsewhere frame_reachable_while_not_decode_stop gives it.  Entry safety is
   asked before the n-th reading only, at a source point before it. *)
Theorem m2v_pull_decode_stop_upto:
  ^(bnorm ``^m2v_cut_hyps /\ gas_cut n vs s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    decode_stop G tn fn s ==> decode_stop G' tg fn' t``)
Proof
  cheat
QED

(* The whole run is the cut one past the end of the readings. *)
Theorem m2v_pull_decode_stop:
  ^(bnorm ``^m2v_hyps /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    decode_stop G tn fn s ==> decode_stop G' tg fn' t``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src_inv_of F _ _ _ _` (qx_choose_then `lo` assume_tac o
    REWRITE_RULE [o2ConcretizeCutScratchTheory.o2_safe_cut_whole]) >>
  match_mp_tac (Q.INST [`n` |-> `SUC (LENGTH (vs:venom_state).vs_gas_readings)`]
    m2v_pull_decode_stop_upto) >>
  rpt conj_tac >~ [`gas_cut _ _ _`]
  >- rewrite_tac[o1SafeUptoTheory.gas_cut_whole] >>
  first_assum ACCEPT_TAC
QED

Triviality m2v_decode_head_not_error:
  active_inst fn i s /\ decode_stop G tn fn s ==> !e. step_inst_base i s <> Error e
Proof
  strip_tac >>
  `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
        get_instruction bb s.vs_inst_idx = SOME i /\ decode_abort_prefix_at bb s` by
    (fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def] >>
     metis_tac[active_inst_selected_block]) >>
  pop_assum strip_assume_tac >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  Cases_on `MEM (EL s.vs_inst_idx bb.bb_instructions).inst_opcode [MLOAD; ILOAD; SHA3]`
  >- gvs[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  fs[decodeAbortDefsTheory.decode_abort_prefix_at_def] >>
  drule (Q.INST_TYPE [`:'a` |-> `:instruction`] DROP_EL_CONS) >>
  disch_then (fn th => fs[th, decodeAbortDefsTheory.pure_decode_run_def]) >>
  gvs[decodeAbortDefsTheory.decode_fault_at_def, step_inst_base_opcode_eqs, AllCaseEqs(), LET_THM]
QED

Triviality m2v_supply_kept:
  ^(bnorm ``
    ~(i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    ~(i.inst_opcode = MLOAD /\ (^m2v_Ti fn i).inst_opcode = ASSIGN) /\
    ~(i.inst_opcode = MSTORE /\ (^m2v_Ti fn i).inst_opcode = ASSIGN) ==>
    ^m2v_Ti fn i = i``)
Proof
  Cases_on `i.inst_opcode = RETURN` >> simp[] >>
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[])
QED

(* Coherence outside the held decode-stop clause. *)
Theorem m2v_coherence:
  ^(m2v_close_mode (list_mk_conj (map (m2v_obligation_at m2v_mode) [7, 8, 9, 10])))
Proof
  rpt gen_tac >> conj_tac >- simp[m2v_supply_first_label] >>
  conj_tac
  >- (rpt strip_tac >>
      drule_then (qspecl_then [`fn`, `fsup fn`] strip_assume_tac) m2v_lookup_supply_block >>
      Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
      drule_then assume_tac venomExecProofsTheory.lookup_block_label >>
      gvs[m2v_transform_function_supply_raw_def]) >>
  conj_tac
  >- (strip_tac >> rpt gen_tac >> strip_tac >> Cases_on `inst.inst_opcode = RETURN`
      >- gvs[] >>
      Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands) (m2v_promo_list fn)`
      >- simp[m2v_rewrite_inst_supply_def] >>
      rename1 `FIND _ _ = SOME promo` >> PairCases_on `promo` >>
      simp[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
      rpt (CASE_TAC >> gvs[is_terminator_def])) >>
  rpt strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac frame_reachable_functions_member >>
  `wf_function fn` by fs[o1_ctx_shape_at_def, EVERY_MEM, o1_fn_shape_at_def] >>
  `bb_well_formed bb` by metis_tac[wf_function_def, lookup_block_MEM] >>
  drule_then (qspecl_then [`fn`, `fsup fn`] strip_assume_tac) m2v_lookup_supply_block >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
  drule_then assume_tac venomExecProofsTheory.lookup_block_label >>
  gvs[m2v_transform_function_supply_raw_def] >>
  mp_tac (Q.INST [`fn` |-> `fn`, `su` |-> `sb`, `k` |-> `s.vs_inst_idx`,
                   `i` |-> `inst`, `bb` |-> `bb`] m2v_supply_block_cursor) >>
  simp[] >> strip_tac >> gvs[] >>
  `j.inst_id = (^(bnorm ``^m2v_Ti fn inst``)).inst_id` by metis_tac[] >>
  gvs[instruction_component_equality]
QED

val m2v_kept_restrict_step_statement = ``
  !i t te (fresh:string set).
    step_inst_base i t = OK te /\
    (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
    (!v. MEM v i.inst_outputs ==> v NOTIN fresh) ==>
    step_inst_base i (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) =
    OK (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh))``

Theorem m2v_kept_restrict_step[local]:
  ^m2v_kept_restrict_step_statement
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  `state_equiv fresh t tr` by
    simp[Abbr `tr`, state_equiv_frame, lookup_var_def, FLOOKUP_DRESTRICT] >>
  drule_all step_inst_result_equiv >>
  Cases_on `step_inst_base i tr` >> simp[result_equiv_def] >>
  rename1 `step_inst_base i tr = OK u` >> strip_tac >>
  `i.inst_opcode <> INVOKE` by
    (strip_tac >> fs[step_inst_base_opcode_eqs]) >>
  `!v. v IN fresh ==> lookup_var v u = NONE` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`fuel:num`, `C:venom_context`, `i`, `tr`, `u`, `v`]
       step_inst_preserves_non_output) >>
     impl_tac >- (simp[step_inst_non_invoke] >> metis_tac[]) >>
     simp[Abbr `tr`, lookup_var_def, FLOOKUP_DRESTRICT]) >>
  qpat_x_assum `state_equiv fresh te u`
    (strip_assume_tac o REWRITE_RULE [state_equiv_frame]) >>
  `u.vs_vars = DRESTRICT te.vs_vars (COMPL fresh)` by
    (simp[FLOOKUP_EXT, FUN_EQ_THM, FLOOKUP_DRESTRICT] >> gen_tac >>
     Cases_on `x IN fresh` >> fs[lookup_var_def]) >>
  qpat_assum `state_frame te = state_frame u`
    (mp_tac o REWRITE_RULE [state_frame_eq_reconstruct]) >> simp[]
QED

(* Source progress at the visit: a target OK step at a rewritten or kept
   instruction is a source step that does not error. *)
Theorem m2v_pull_source_progress:
  ^(bnorm ``^m2v_hyps /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    ~(i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    step_inst_base (^m2v_Ti fn i) t = OK te ==>
    !e. step_inst_base i s <> Error e``)
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then assume_tac frame_reachable_functions_member >>
  `EVERY wf_function C.ctx_functions` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `active_inst fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw,
              contextRawReachableTheory.raw_reachable_active] >>
  Cases_on `decode_stop G tn fn s` >- metis_tac[m2v_decode_head_not_error] >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_MEM] >>
  `(!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. MEM v i.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `!ao. MEM (Var ao) i.inst_operands ==> ?addr. eval_operand (Var ao) s = SOME addr` by
    (`EVERY wf_ssa C.ctx_functions` by
       fs[EVERY_MEM, o2_fn_row_djmp_inv_def, o2_fn_row_def] >>
     rpt strip_tac >>
     `ao IN FDOM s.vs_vars` by metis_tac[o2RunRemoveUnusedKeepTheory.ru_frame_var_defined] >>
     simp[eval_operand_def, lookup_var_def, FLOOKUP_DEF]) >>
  Cases_on `^(bnorm ``i.inst_opcode = MSTORE /\ (^m2v_Ti fn i).inst_opcode = ASSIGN``)`
  >- (gvs[] >> drule_all_then strip_assume_tac m2v_store_dispatch >>
      `?y. eval_operand value t = SOME y` by
        (qpat_assum `FST (m2v_rewrite_inst_supply _ _ i) = _` (fn th =>
           qpat_assum `step_inst_base _ t = OK te` (mp_tac o REWRITE_RULE [th])) >>
         Cases_on `eval_operand value t` >> simp[step_inst_base_opcode_eqs]) >>
      `!v. value = Var v ==> v NOTIN m2v_fresh_vars fn` by metis_tac[MEM] >>
      `eval_operand value (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))) =
        eval_operand value t` by (irule m2v_eval_restricted >> simp[]) >>
      `IS_SOME (eval_operand value s)` by
        (drule taint_agree_operand_defined >>
         disch_then (qspec_then `value` mp_tac) >> simp[]) >>
      `?addr. eval_operand (Var ao) s = SOME addr` by metis_tac[MEM] >>
      Cases_on `eval_operand value s` >> gvs[] >>
      simp[step_inst_base_opcode_eqs, exec_write2_def]) >>
  Cases_on `^(bnorm ``i.inst_opcode = MLOAD /\ (^m2v_Ti fn i).inst_opcode = ASSIGN``)`
  >- (gvs[] >> drule_all_then strip_assume_tac m2v_load_dispatch >>
      `?out. i.inst_outputs = [out]` by
        (`LENGTH i.inst_outputs = 1` by fs[inst_wf_def] >> metis_tac[LENGTH_EQ_1]) >>
      `?addr. eval_operand (Var ao) s = SOME addr` by metis_tac[MEM] >>
      simp[step_inst_base_opcode_eqs, exec_read1_def]) >>
  `^(bnorm ``^m2v_Ti fn i``) = i` by metis_tac[m2v_supply_kept] >>
  `step_inst_base i t = OK te` by metis_tac[] >>
  Cases_on `i.inst_opcode = RETURNDATACOPY`
  >- (drule_all taint_agree_restricted_returndatacopy_source_ok >> strip_tac >> simp[]) >>
  `i.inst_opcode <> DRET` by (strip_tac >> fs[is_terminator_def]) >>
  `step_inst_base i
      (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))) =
    OK (te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn)))` by
    (irule m2v_kept_restrict_step >> simp[]) >>
  `terminates (step_inst_base i s)` by
    (irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_kept_step_terminates) >> simp[] >>
     qexistsl_tac [`D`, `^(bnorm ``^m2v_promoted_bytes fn s stk``)`, `ctx_has_dalloca C`, `fn`,
       `t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))`, `tn`] >>
     simp[passSimulationDefsTheory.terminates_def]) >>
  Cases_on `step_inst_base i s` >> fs[passSimulationDefsTheory.terminates_def]
QED

Theorem m2v_pull_source_progress_upto:
  ^(bnorm ``^m2v_cut_hyps /\ gas_cut n vs s /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    ~(i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    ~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE /\
    step_inst_base (^m2v_Ti fn i) t = OK te ==>
    !e. step_inst_base i s <> Error e``)
Proof
  cheat
QED

(* The provenance clause of m2v_pull across a promoted store: the stored
   value has no provenance at a reachable point (o2_ptr_ok's address-only
   use of a pointer variable at MSTORE, and provenance only on fn_pv). *)
Theorem m2v_promoted_store_no_prov:
  ^(bnorm ``^m2v_hyps /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn inst s /\
    inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
    MEM (ao,pvar,32) (m2v_promo_list fn) ==>
    op_prov G value = NONE``)
Proof
  strip_tac >> drule frame_reachable_while_unrestricted >> strip_tac >>
  `?P. EVERY (o2_ptr_ok P) C.ctx_functions` by
    (fs[src_inv_of_def, taintAgreeReadWindowTheory.ptr_discipline_of_def, EVERY_MEM] >> metis_tac[]) >>
  drule o2PtrProvenanceTheory.o2_frame_reachable_prov_support >> disch_then (qspec_then `P` mp_tac) >> simp[] >> strip_tac >>
  `active_inst fn inst s` by (fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `o2_ptr_ok P fn` by fs[EVERY_MEM] >>
  `ptr_use_o2_ok P (fn_pv P fn) inst` by
    (qpat_x_assum `o2_ptr_ok _ _` (strip_assume_tac o REWRITE_RULE [o2_ptr_ok_def]) >>
     qpat_assum `MEM inst (fn_insts fn)` (fn member =>
       qpat_assum `!i. MEM i (fn_insts fn) ==> _`
         (strip_assume_tac o C MATCH_MP member o Q.SPEC `inst`)) >> fs[]) >>
  Cases_on `value` >> gvs[op_prov_def] >> rename1 `FLOOKUP G v = NONE` >>
  qpat_x_assum `ptr_use_o2_ok _ _ _` mp_tac >>
  simp[ptr_use_o2_ok_def, pointerConfinedDefsTheory.is_pointer_preserving_op_def, ptr_addr_only_def,
       mem_write_ops_def, mem_read_ops_def] >>
  disch_then (qspec_then `v` mp_tac) >> Cases_on `ao = v` >> simp[] >>
  fs[SUBSET_DEF, flookup_thm] >> metis_tac[]
QED

(* No point is asked: the text reads the static part of the hypotheses only. *)
Theorem m2v_promoted_store_no_prov_upto:
  ^(bnorm ``^m2v_cut_hyps /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn inst s /\
    inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var ao; value] /\
    MEM (ao,pvar,32) (m2v_promo_list fn) ==>
    op_prov G value = NONE``)
Proof
  cheat
QED


(* Row 2: a non-terminator, non-INVOKE target step: a rewritten MSTORE or
   MLOAD, a kept instruction, or the MSTORE inserted before a promoted
   RETURN (the source does not step). *)
Triviality m2v_revert_not_at_nonendpoint:
  wf_function fn /\ active_inst fn i s /\
  i.inst_opcode <> RETURNDATACOPY /\ i.inst_opcode <> REVERT ==>
  ~in_revert_forward fn s
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  simp[in_revert_forward_def, revert_forward_at_def] >>
  rpt strip_tac >> gvs[revert_forward_pair_def]
QED

Triviality m2v_revert_window_next:
  s1.vs_current_bb = s.vs_current_bb /\ s1.vs_inst_idx = SUC s.vs_inst_idx /\
  ~in_revert_forward fn s /\
  ~(?bb a z. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
     revert_forward_pair bb a z /\ a < s.vs_inst_idx /\ s.vs_inst_idx <= z) ==>
  ~(?bb a z. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
     revert_forward_pair bb a z /\ a < s1.vs_inst_idx /\ s1.vs_inst_idx <= z)
Proof
  strip_tac >> rpt strip_tac >>
  `~(a < s.vs_inst_idx /\ s.vs_inst_idx <= z)` by metis_tac[] >>
  `a = s.vs_inst_idx` by decide_tac >>
  fs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]
QED

Theorem m2v_pull_step:
  ^(m2v_pull_row 1)
Proof
  strip_tac >>
  MAP_EVERY Q.X_GEN_TAC [`stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `j1`, `t`, `te`, `fuel`] >>
  PURE_REWRITE_TAC [pullback_at_def, mode_step_taint_false] >> BETA_TAC >>
  DISCH_THEN (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN
      (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC
          (CONJUNCTS_THEN2 ASSUME_TAC
            (CONJUNCTS_THEN2 ASSUME_TAC
              (CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC))))))
    STRIP_ASSUME_TAC) >>
  rename1 `frame_reachable_while F _ vs C stk PG G tn fn i s` >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `EVERY wf_function C.ctx_functions` by
    (simp[EVERY_MEM] >> metis_tac[m2v_row8_source_facts]) >>
  `wf_function fn /\ active_inst fn i s` by
    (conj_tac >- fs[EVERY_MEM] >>
     drule_all frameRawProjectionTheory.frame_reachable_raw >>
     disch_then (MATCH_ACCEPT_TAC o MATCH_MP
       (SPEC_ALL contextRawReachableTheory.raw_reachable_active))) >>
  qpat_x_assum `(_ /\ _ /\ _) \/ _` strip_assume_tac
  >- (Cases_on `i.inst_opcode = RETURN /\ ^(bnorm ``^m2v_Ti fn i``) <> i`
      >- suspend "inserted_store" >>
      Cases_on `i.inst_opcode = ALLOCA` >- suspend "kept_alloca" >>
      suspend "ordinary")
  >- gvs[is_terminator_def] >>
  suspend "revert_forward"
QED

Resume m2v_pull_step[inserted_store]:
  qpat_x_assum `i.inst_opcode = RETURN /\ _` strip_assume_tac >>
  qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  match_mp_tac (Q.INST [`C'` |-> `C':venom_context`,
    `fuel` |-> `fuel:num`, `t` |-> `t:venom_state`, `tg` |-> `tg:taint`]
    m2v_pull_inserted_store) >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Resume m2v_pull_step[kept_alloca]:
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  `^(bnorm ``^m2v_Ti fn i``) = i` by
    (simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
     PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def]) >>
  `j = i` by
    (qpat_assum `j.inst_id <> _ ==> _` mp_tac >>
     simp[] >> strip_tac >>
     qpat_assum `(j with inst_id := _) = _` mp_tac >>
     simp[instruction_component_equality]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    metis_tac[m2v_row8_source_facts] >>
  qpat_assum `active_inst fn i s` (assume_tac o MATCH_MP active_inst_mem_fn_insts) >>
  `inst_wf i` by (irule fn_inst_wf_MEM >> qexists_tac `fn` >> simp[]) >>
  `?sz out. i.inst_operands = [Lit sz] /\ i.inst_outputs = [out]` by
    (fs[inst_wf_def] >> Cases_on `i.inst_outputs` >> gvs[LENGTH_EQ_NUM]) >>
  `out NOTIN m2v_fresh_vars fn` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `step_inst_base i t = OK te` by fs[step_inst_non_invoke] >>
  drule_all_then strip_assume_tac m2v_alloca_project_step >>
  `step_inst fuel C i s = OK se` by simp[step_inst_non_invoke] >>
  drule_all_then strip_assume_tac venomInstProofsTheory.step_preserves_control_flow >>
  `se.vs_current_bb = s.vs_current_bb /\ te.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ _ tn s _`
       (fn th =>
         let val fr = MATCH_MP taint_agree_frame th in
           mp_tac (Q.AP_TERM `\v:venom_state. v.vs_current_bb` fr) >>
           mp_tac (Q.AP_TERM `\v:venom_state. v.vs_inst_idx` fr)
         end) >> simp[]) >>
  mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[] >> strip_tac >>
  `~decode_stop G tn fn s` by
    (drule (Q.INST [`retaint` |-> `F`] frame_reachable_while_not_decode_stop) >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG (step_prov PG G i se) (step_taint i s se tn) fn i1
      (se with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `se`, `fuel`]
       frame_reachable_while_next) >>
     simp[]) >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  suspend "kept_alloca_pair"
QED

Resume m2v_pull_step[ordinary]:
  Cases_on `i.inst_opcode = MSTORE /\
    (^(bnorm ``^m2v_Ti fn i``)).inst_opcode = ASSIGN`
  >- suspend "promoted_mstore" >>
  suspend "ordinary_except_mstore"
QED

Resume m2v_pull_step[promoted_mstore]:
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  qpat_x_assum `i.inst_opcode = MSTORE /\ _` strip_assume_tac >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    metis_tac[m2v_row8_source_facts] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `i.inst_outputs = []` by (drule_all fn_inst_wf_MEM >> simp[inst_wf_def]) >>
  drule_all_then strip_assume_tac m2v_store_dispatch >>
  `j = i with <|inst_opcode := ASSIGN; inst_operands := [value]; inst_outputs := [pvar]|>` by
    (qpat_assum `j.inst_id <> _ ==> _` mp_tac >> simp[] >> strip_tac >>
     qpat_assum `(j with inst_id := _) = _` mp_tac >>
     simp[instruction_component_equality]) >>
  qpat_x_assum `j = _` SUBST_ALL_TAC >>
  `!v. value = Var v ==> v NOTIN m2v_fresh_vars fn` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  `!e. step_inst_base i s <> Error e` by
    (match_mp_tac m2v_pull_source_progress >>
     rpt conj_tac >> fs[is_terminator_def, step_inst_non_invoke] >>
     first_assum ACCEPT_TAC) >>
  `?a x y. lookup_var ao s = SOME a /\ eval_operand value s = SOME x /\
     word_agree_except (op_taint tn value) x y /\
     step_inst_base i s = OK (mstore (w2n a) x s) /\ te = update_var pvar y t` by
    (mp_tac (Q.INST [`r` |-> `step_inst_base i s`, `inst` |-> `i:instruction`,
       `pvar` |-> `pvar:string`, `fresh` |-> `m2v_fresh_vars fn`,
       `dyn` |-> `ctx_has_dalloca C`, `X` |-> `^(bnorm ``^m2v_promoted_bytes fn s stk``)`]
       m2v_store_steps) >>
     impl_tac >- (rpt conj_tac >> simp[]) >>
     fs[step_inst_non_invoke] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  suspend "promoted_mstore_pair"
QED

Resume m2v_pull_step[promoted_mstore_pair]:
  qabbrev_tac `j = i with <|inst_opcode := ASSIGN; inst_operands := [value]; inst_outputs := [pvar]|>` >>
  qabbrev_tac `se = mstore (w2n a) x s` >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (fn th =>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_current_bb` th) >>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_inst_idx` th)) >> simp[]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  `~decode_stop G tn fn s` by
    (drule (Q.INST [`retaint` |-> `F`] frame_reachable_while_not_decode_stop) >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def,
          decodeAbortDefsTheory.operand_only_opcode_def]) >>
  mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[Abbr `se`, mstore_preserves, update_var_preserves] >>
  strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG (step_prov PG G i se) (step_taint i s se tn) fn i1
      (se with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `se`, `fuel`]
       frame_reachable_while_next) >>
     simp[step_inst_non_invoke]) >>
  `op_prov G value = NONE` by
    (match_mp_tac (Q.INST [`inst` |-> `i:instruction`] m2v_promoted_store_no_prov) >>
     rpt conj_tac >> simp[]) >>
  `op_prov G' value = NONE` by (Cases_on `value` >> fs[op_prov_def]) >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac
  >- (simp[Abbr `j`, step_prov_def, out_prov_def, set_prov_def, first_prov_def,
            FLOOKUP_DRESTRICT, DRESTRICT_UNIV] >>
      gen_tac >> Cases_on `v IN m2v_fresh_vars fn` >> simp[] >>
      `v <> pvar` by metis_tac[] >> simp[]) >>
  conj_tac
  >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  `~in_revert_forward fn s` by
    (match_mp_tac (Q.INST [`i` |-> `i:instruction`] m2v_revert_not_at_nonendpoint) >> simp[]) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
               suspend "promoted_mstore_carry") >>
  match_mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_revert_window_next) >>
  conj_tac >- (simp[Abbr `se`, mstore_preserves]) >>
  conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC
QED

Triviality m2v_store_taint_other_region:
  regions_disjoint (a,32) (b,32) ==>
  mem_word_taint M b SUBSET
  mem_word_taint ((M DIFF {k | a <= k /\ k < a + 32}) UNION N) b
Proof
  simp[mem_word_taint_def, SUBSET_DEF, regions_disjoint_def] >>
  rpt strip_tac >> decide_tac
QED

Resume m2v_pull_step[promoted_mstore_carry]:
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  `in_promoted_region fn (se with vs_inst_idx := SUC s.vs_inst_idx) =
      in_promoted_region fn s` by simp[Abbr `se`, FUN_EQ_THM, in_promoted_region_def, mstore_preserves] >>
  `!k. w2n a <= k /\ k < w2n a + 32 ==> k IN X` by
    (mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_promo_store_regions) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[Abbr `X`]) >>
  `!root p addr. MEM (root,p,32) (m2v_promo_list fn) /\ lookup_var root s = SOME addr ==>
      if p = pvar then root = ao else regions_disjoint (w2n a,32) (w2n addr,32)` by
    (mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_promo_store_regions) >>
     impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]) >>
  `~in_revert_forward fn s` by
    (strip_tac >> fs[in_revert_forward_def] >>
     `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     `?b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
          get_instruction b s.vs_inst_idx = SOME i` by
       metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
     pop_assum strip_assume_tac >> gvs[] >>
     drule_all memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  `!f root p addr. MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
      lookup_var root f.cf_state = SOME addr ==> regions_disjoint (w2n a,32) (w2n addr,32)` by
    (`?ai. MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\ ai.inst_outputs = [ao]` by
       metis_tac[m2v_promo_list_is_alloca] >>
     pop_assum strip_assume_tac >>
     `FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n a,32)` by metis_tac[] >>
     mp_tac (Q.INST [`aid` |-> `ai.inst_id`, `inst` |-> `i:instruction`] m2v_store_saved_regions) >>
     impl_tac >- (rpt conj_tac >> simp[]) >> simp[]) >>
  `step_taint i s se tn =
      tn with t_mem := (tn.t_mem DIFF {k | w2n a <= k /\ k < w2n a + 32}) UNION
                        {w2n a + k | k IN op_taint tn value}` by
    (mp_tac (Q.INST [`inst` |-> `i:instruction`, `w` |-> `x:bytes32`] m2v_mstore_taint) >>
     simp[Abbr `se`]) >>
  `eval_operand value t = SOME y` by
    (qpat_assum `te = update_var pvar y t` (fn th =>
       qpat_x_assum `step_inst fuel C' _ t = OK te` (mp_tac o REWRITE_RULE [th])) >>
     Cases_on `eval_operand value t` >>
     simp[Abbr `j`, step_inst_non_invoke, step_inst_base_opcode_eqs,
          lookup_var_update] >>
     disch_then (mp_tac o Q.AP_TERM `lookup_var pvar`) >> simp[lookup_var_update]) >>
  `step_taint j t te tg = tg with t_var := tg.t_var |+ (pvar,op_taint tg value)` by
    simp[Abbr `j`, step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
         source_memory_write_ranges_def, range_bytes_def, out_taint_def, new_site_bytes_def,
         store_taint_def, imm_taint_def, adopt_reset_def, set_var_taint_def, update_var_def,
         taint_component_equality, EXTENSION, FLOOKUP_DEF, SF CONJ_ss] >>
  `op_taint tg value SUBSET op_taint tn value` by (Cases_on `value` >> fs[op_taint_def]) >>
  suspend "promoted_mstore_conjuncts"
QED

Resume m2v_pull_step[promoted_mstore_conjuncts]:
  qabbrev_tac `M = (tn.t_mem DIFF {k | w2n a <= k /\ k < w2n a + 32}) UNION
                    {w2n a + k | k IN op_taint tn value}` >>
  `!b. regions_disjoint (w2n a,32) (b,32) ==>
       mem_word_taint tn.t_mem b SUBSET mem_word_taint M b` by
    (gen_tac >> strip_tac >> simp[Abbr `M`] >>
     irule m2v_store_taint_other_region >> first_assum ACCEPT_TAC) >>
  rpt conj_tac
  >- (qpat_assum `LIST_REL _ stk stk'` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      REWRITE_TAC [LIST_REL_EL_EQN] >>
      strip_tac >> conj_tac >- simp[] >>
      gen_tac >> disch_tac >> rename1 `n < LENGTH stk` >>
      qpat_assum `!k. k < LENGTH stk ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> DISCH_THEN STRIP_ASSUME_TAC >> simp[] >>
      conj_tac
      >- (qexistsl_tac [`saved`, `saved_tg`] >> simp[] >>
          rpt strip_tac >> irule SUBSET_TRANS >>
          qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >>
          metis_tac[EL_MEM]) >>
      `!root p va. MEM (root,p,32) (m2v_promo_list (EL n stk).cf_fn) /\
        lookup_var root (EL n stk).cf_state = SOME va ==>
        regions_disjoint (w2n a,32) (w2n va,32)` by metis_tac[EL_MEM] >>
      qspecl_then [`w2n a`, `x`, `tn`, `s`, `(EL n stk).cf_fn`,
        `(EL n stk).cf_state`, `(EL n stk').cf_state`, `op_taint tn value`]
        mp_tac m2v_store_saved_word >>
      simp[Abbr `M`, Abbr `se`, mload_def] >>
      impl_tac >- (conj_tac >> fs[mload_def] >> first_assum ACCEPT_TAC) >> simp[])
  >- (`taint_agree (ctx_has_dalloca C) D X (tn with t_mem := M) se
        (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        (mp_tac (Q.INST [`X` |-> `X:num set`, `dyn` |-> `ctx_has_dalloca C`,
           `t` |-> `t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))`]
           (Q.SPECL [`w2n (a:bytes32)`, `x`, `op_taint tn value`] m2v_hidden_mstore)) >>
         simp[Abbr `M`, Abbr `se`]) >>
      `(update_var pvar y t with vs_vars :=
          DRESTRICT (update_var pvar y t).vs_vars (COMPL (m2v_fresh_vars fn))) =
        t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` by
        simp[m2v_fresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [FLOOKUP_DRESTRICT] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC s.vs_inst_idx`) >>
      gvs[] >>
      qpat_assum `taint_agree _ _ X (tn with t_mem := M) se _`
        (mp_tac o Q.INST [`n` |-> `SUC s.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >>
      simp[])
  >- (simp[Abbr `se`, mstore_preserves] >>
      mp_tac (Q.INST [`inst` |-> `i:instruction`, `next` |-> `i1:instruction`,
                      `t'` |-> `te:venom_state`] m2v_next_slots) >>
      simp[Abbr `j`, step_inst_non_invoke] >>
      impl_tac
      >- (conj_tac
          >- (qpat_x_assum `active_inst fn i1 _` mp_tac >>
              simp[active_inst_def, mstore_preserves]) >>
          simp[step_inst_base_opcode_eqs]) >>
      simp[])
  >- (simp[Abbr `se`, allocas_non_overlapping_def, mstore_preserves] >>
      fs[allocas_non_overlapping_def] >> first_assum ACCEPT_TAC)
  >- (fs[Abbr `se`, lookup_var_def, mstore_preserves, mstore_def] >> first_assum ACCEPT_TAC)
  >- (mp_tac (Q.SPEC `op_taint tn value` m2v_mstore_pvar_word) >>
      fs[Abbr `M`, Abbr `se`, lookup_var_def, mload_def] >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[])
  >- (simp[Abbr `se`, mstore_preserves] >> gen_tac >> disch_tac >>
      Cases_on `b IN X` >- fs[Abbr `X`] >>
      `b IN tn.t_mem` by
        (qpat_x_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >> simp[]) >>
      `~(w2n a <= b /\ b < w2n a + 32)` by metis_tac[] >>
      simp[Abbr `M`])
  >- (gen_tac >> strip_tac >> `v <> pvar` by metis_tac[] >>
      qpat_x_assum `!v. _ ==> op_taint tg _ SUBSET _` (qspec_then `v` mp_tac) >>
      simp[op_taint_def, FLOOKUP_UPDATE])
  >- simp[]
  >- simp[]
  >- simp[]
  >> simp[Abbr `se`, lookup_var_def, mstore_def, op_taint_def, FLOOKUP_UPDATE] >>
  rpt gen_tac >> strip_tac >> rename1 `MEM (root,p,32) (m2v_promo_list fn)` >>
  Cases_on `p = pvar` >> simp[]
  >- (`root = ao` by metis_tac[m2v_promo_list_pvar_unique, pairTheory.PAIR_EQ] >>
      `addr = a` by fs[lookup_var_def] >>
      gvs[] >> irule SUBSET_TRANS >> qexists_tac `op_taint tn value` >>
      simp[Abbr `M`, SUBSET_DEF, mem_word_taint_def] >>
      rpt strip_tac >>
      `op_taint tn value SUBSET {k | k < 32}` by
        (irule dload_op_taint_bound >>
         qpat_assum `frame_reachable F vs C stk PG G tn fn i s`
           (ACCEPT_TAC o CONJUNCT1 o MATCH_MP (SPEC_ALL dload_reachable_taint_bounds))) >>
      fs[SUBSET_DEF, op_taint_def] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _`
    (qspecl_then [`root`, `p`, `addr`] mp_tac) >>
  simp[lookup_var_def, op_taint_def] >>
  strip_tac >> irule SUBSET_TRANS >> qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >>
  simp[] >> metis_tac[lookup_var_def]
QED

Resume m2v_pull_step[kept_alloca_pair]:
  `raw_reachable vs C fn i s` by
    (drule_all frameRawProjectionTheory.frame_reachable_raw >> simp[]) >>
  `o1_initial_state_ok vs /\ mem_inv raw_mem_ok C vs` by
    fs[src_inv_of_def] >>
  `alloca_inv s` by
    (drule ld_raw_reachable_alloca_inv >> fs[o1_initial_state_ok_def, alloca_inv_empty]) >>
  `s.vs_alloca_next < dimword (:256)` by
    (qpat_assum `mem_inv raw_mem_ok C vs` mp_tac >>
     PURE_REWRITE_TAC [mem_inv_raw_reachable] >>
     disch_then (mp_tac o Q.SPECL [`fn`, `i`, `s`] o CONJUNCT2) >>
     simp[raw_mem_ok_def]) >>
  `alloca_bridge fn s` by
    (drule m2v_raw_alloca_bridge >> simp[] >> metis_tac[m2v_row8_source_facts]) >>
  `alloca_bridge fn se` by
    (irule m2v_scratch_step_bridge >> simp[] >>
     qexistsl_tac [`C`, `fuel`, `i`, `s`] >> simp[]) >>
  `(se:venom_state).vs_allocas = te.vs_allocas /\
   s.vs_allocas = t.vs_allocas /\ new_site_bytes t te = new_site_bytes s se` by
    (qpat_assum `taint_agree _ _ _ tn s _` (mp_tac o MATCH_MP taint_agree_frame) >>
     qpat_assum `taint_agree _ _ _ (step_taint i s se tn) se _`
       (mp_tac o MATCH_MP taint_agree_frame) >>
     simp[venom_state_component_equality, new_site_bytes_def] >> metis_tac[]) >>
  drule_all_then strip_assume_tac
    (Q.INST [`s` |-> `s:venom_state`, `se` |-> `se:venom_state`] m2v_alloca_frame) >>
  `!pvar. pvar IN m2v_fresh_vars fn ==> lookup_var pvar te = lookup_var pvar t` by
    (rpt strip_tac >>
     mp_tac (Q.SPECL [`fuel`, `C'`, `i`, `t`, `te`, `pvar`] step_inst_preserves_non_output) >>
     simp[] >> metis_tac[]) >>
  `!v. op_taint (step_taint i t te tg) (Var v) =
        if v = out then {} else op_taint tg (Var v)` by
    (gen_tac >> Cases_on `v = out` >>
     simp[m2v_alloca_taint_fields, op_taint_def, set_var_taint_def, FLOOKUP_UPDATE]) >>
  `!v. op_taint (step_taint i s se tn) (Var v) =
        if v = out then {} else op_taint tn (Var v)` by
    (gen_tac >> Cases_on `v = out` >>
     simp[m2v_alloca_taint_fields, op_taint_def, set_var_taint_def, FLOOKUP_UPDATE]) >>
  mp_tac (Q.INST [`s` |-> `s:venom_state`, `se` |-> `se:venom_state`,
    `t` |-> `t:venom_state`, `te` |-> `te:venom_state`] m2v_alloca_promoted_values) >>
  impl_tac
  >- (rpt conj_tac >> asm_simp_tac bool_ss [] >>
      rpt strip_tac >> fs[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
  strip_tac >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `X1 = ^(bnorm ``^m2v_promoted_bytes fn se stk``)` >>
  `X SUBSET X1` by
    (simp[Abbr `X`, Abbr `X1`, SUBSET_DEF, in_promoted_region_def] >>
     rpt strip_tac >> metis_tac[]) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac
  >- (simp[step_prov_def, set_prov_def, out_prov_def] >>
      Cases_on `FLOOKUP te.vs_allocas i.inst_id` >>
      simp[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >> gen_tac >>
      Cases_on `v = out` >> simp[]) >>
  conj_tac
  >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  `~in_revert_forward fn s` by
    (match_mp_tac (Q.INST [`i` |-> `i:instruction`] m2v_revert_not_at_nonendpoint) >> simp[]) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
               suspend "kept_alloca_invariant") >>
  match_mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_revert_window_next) >>
  conj_tac >- (simp[] >> metis_tac[venomInstProofsTheory.step_preserves_control_flow]) >>
  conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC
QED

Resume m2v_pull_step[kept_alloca_invariant]:
  `^(bnorm ``^m2v_promoted_bytes fn (se with vs_inst_idx := SUC s.vs_inst_idx) stk``) = X1` by
    simp[Abbr `X1`, EXTENSION, in_promoted_region_def] >>
  `!addr. mload addr (se with vs_inst_idx := SUC s.vs_inst_idx) = mload addr s` by
    simp[mload_def] >>
  `!addr. mem_word_taint tn.t_mem addr SUBSET
            mem_word_taint (step_taint i s se tn).t_mem addr` by
    simp[mem_word_taint_def, m2v_alloca_taint_fields, SUBSET_DEF] >>
  rpt conj_tac
  >- (qpat_assum `LIST_REL _ stk stk'` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      REWRITE_TAC [LIST_REL_EL_EQN] >>
      strip_tac >> conj_tac >- simp[] >>
      gen_tac >> disch_tac >> rename1 `n < LENGTH stk` >>
      qpat_assum `!k. k < LENGTH stk ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      BETA_TAC >> DISCH_THEN STRIP_ASSUME_TAC >> simp[] >>
      conj_tac
      >- (qexistsl_tac [`saved`, `saved_tg`] >> simp[] >>
          conj_tac >- (irule taint_agree_hidden_mono >> qexists_tac `X` >>
                       fs[Abbr `X`]) >>
          rpt strip_tac >> irule SUBSET_TRANS >>
          qexists_tac `mem_word_taint tn.t_mem (w2n addr)` >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >>
      qpat_assum `!ao pvar addr. _ ==> ?w. _` (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
      simp[] >> strip_tac >> qexists_tac `w` >>
      fs[word_agree_except_def, m2v_alloca_taint_fields, arithmeticTheory.ADD_COMM] >>
      metis_tac[])
  >- (simp[] >>
      qpat_assum `taint_agree _ _ _ (step_taint i s se tn) se _`
        (mp_tac o Q.INST [`n` |-> `SUC s.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >>
      simp[venom_state_accfupds] >>
      strip_tac >> irule taint_agree_hidden_mono >> qexists_tac `X` >> fs[Abbr `X`])
  >- (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      `?bb. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
            get_instruction bb s.vs_inst_idx = SOME i` by
        metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup] >>
      pop_assum strip_assume_tac >>
      simp[] >> irule m2v_pvars_set_update_idx >>
      irule m2v_pvars_set_step >> conj_tac
      >- (rpt gen_tac >> strip_tac >>
          gvs[get_instruction_def]) >>
      qexists_tac `t` >> simp[] >>
      metis_tac[m2v_promo_list_in_fresh_vars])
  >- (simp[allocas_non_overlapping_def] >>
      mp_tac (Q.SPECL [`fuel`, `C`, `i`, `s`, `se`]
        allocas_non_overlapping_step_inst) >>
      simp[allocas_non_overlapping_def])
  >- (rpt strip_tac >> rename1 `MEM (ao,pvar,sz1) (m2v_promo_list fn)` >>
      mp_tac (Q.SPECL [`fn`, `ai`, `ao`, `pvar`, `sz1`, `se`, `addr`]
        alloca_bridge_entry) >> fs[lookup_var_def])
  >- (fs[lookup_var_def, mload_def] >> first_assum ACCEPT_TAC)
  >- (simp[m2v_alloca_taint_fields, IN_UNION] >>
      gen_tac >> Cases_on `b IN new_site_bytes s se` >> simp[] >>
      DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) >>
      `b < s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b` by
        (Cases_on `b < s.vs_alloca_next` >> simp[] >>
         qpat_assum `!b. s.vs_alloca_next <= b /\ _ ==> _` (qspec_then `b` mp_tac) >>
         fs[arithmeticTheory.NOT_LESS]) >>
      Cases_on `b IN tn.t_mem` >> simp[] >>
      `b IN X` by
        (qpat_x_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >> simp[]) >>
      `b IN X1` by
        (qpat_assum `X SUBSET X1` (mp_tac o Q.SPEC `b` o REWRITE_RULE [SUBSET_DEF]) >>
         simp[]) >>
      qpat_assum `_ = X1` (mp_tac o Q.AP_TERM `\Y:num set. b IN Y`) >> simp[])
  >- (rpt strip_tac >> Cases_on `v = out` >> simp[])
  >- simp[m2v_alloca_taint_fields]
  >- simp[m2v_alloca_taint_fields]
  >- simp[m2v_alloca_taint_fields]
  >> SIMP_TAC (srw_ss()) [lookup_var_def] >>
  qpat_assum `!ao pvar addr. _ ==> op_taint (step_taint i t te tg) _ SUBSET _`
    (ACCEPT_TAC o SIMP_RULE (srw_ss()) [lookup_var_def])
QED

Resume m2v_pull_step[ordinary_except_mstore]:
  Cases_on `i.inst_opcode = MLOAD /\
    (^(bnorm ``^m2v_Ti fn i``)).inst_opcode = ASSIGN`
  >- suspend "promoted_mload" >>
  suspend "other_kept"
QED

Resume m2v_pull_step[promoted_mload]:
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  qpat_x_assum `i.inst_opcode = MLOAD /\ _` strip_assume_tac >>
  `fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?out. i.inst_outputs = [out]` by
    (drule_all fn_inst_wf_MEM >> simp[inst_wf_def] >>
     Cases_on `i.inst_outputs` >> simp[LENGTH_NIL]) >>
  pop_assum strip_assume_tac >>
  drule_all_then strip_assume_tac m2v_load_dispatch >>
  `j = i with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>` by
    (qpat_assum `j.inst_id <> _ ==> _` mp_tac >> simp[] >> strip_tac >>
     qpat_assum `(j with inst_id := _) = _` mp_tac >>
     simp[instruction_component_equality]) >>
  qpat_x_assum `j = _` SUBST_ALL_TAC >>
  `m2v_promotable_wf fn` by fs[EVERY_MEM] >>
  `IS_SOME (lookup_var pvar t)` by
    (irule m2v_load_slot_bound >> qexistsl_tac [`ao`, `fn`, `i`, `s`] >> simp[]) >>
  `out NOTIN m2v_fresh_vars fn` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  `!root p sz. MEM (root,p,sz) (m2v_promo_list fn) ==> root <> out` by
    (rpt strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
     rename1 `ai.inst_opcode = ALLOCA` >>
     `ai = i` by metis_tac[ssa_alloca_output_unique, MEM] >> fs[]) >>
  `!e. step_inst_base i s <> Error e` by
    (match_mp_tac m2v_pull_source_progress >>
     rpt conj_tac >> fs[is_terminator_def, step_inst_non_invoke] >> first_assum ACCEPT_TAC) >>
  `?a y. lookup_var ao s = SOME a /\
     word_agree_except (mem_word_taint tn.t_mem (w2n a)) (mload (w2n a) s) y /\
     step_inst_base i s = OK (update_var out (mload (w2n a) s) s) /\ te = update_var out y t` by
    (mp_tac (Q.INST [`r` |-> `step_inst_base i s`, `inst` |-> `i:instruction`] m2v_load_steps) >>
     impl_tac >- (rpt conj_tac >> fs[] >> first_assum ACCEPT_TAC) >>
     fs[step_inst_non_invoke] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  suspend "promoted_mload_pair"
QED

Resume m2v_pull_step[promoted_mload_pair]:
  qabbrev_tac `j = i with <|inst_opcode := ASSIGN; inst_operands := [Var pvar]|>` >>
  qabbrev_tac `se = update_var out (mload (w2n a) s) s` >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (fn th =>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_current_bb` th) >>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_inst_idx` th)) >> simp[]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by simp[is_terminator_def] >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     `decode_stop G' tg (^(bnorm ``^m2v_Tf fn``)) t` by
       (match_mp_tac (Q.INST [`i` |-> `i:instruction`, `j` |-> `j:instruction`,
          `PG'` |-> `PG:(num # num) option list`] m2v_pull_decode_stop) >>
        rpt conj_tac >~ [`(_ /\ _ /\ _) \/ _`]
        >- (disj1_tac >> rpt conj_tac >> fs[Abbr `j`] >> first_assum ACCEPT_TAC) >>
        simp[] >> first_assum ACCEPT_TAC) >>
     fs[]) >>
  mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[Abbr `se`, update_var_preserves] >>
  strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG (step_prov PG G i se) (step_taint i s se tn) fn i1
      (se with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `se`, `fuel`]
       frame_reachable_while_next) >>
     simp[step_inst_non_invoke]) >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac
  >- (simp[Abbr `j`, step_prov_def, out_prov_def, set_prov_def, first_prov_def, op_prov_def,
            FLOOKUP_DRESTRICT, DRESTRICT_UNIV] >>
      gen_tac >> Cases_on `v = out` >> simp[op_prov_def]) >>
  conj_tac
  >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  `~in_revert_forward fn s` by
    (match_mp_tac (Q.INST [`i` |-> `i:instruction`] m2v_revert_not_at_nonendpoint) >> simp[]) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
               suspend "promoted_mload_carry") >>
  match_mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_revert_window_next) >>
  conj_tac >- (simp[Abbr `se`, update_var_preserves]) >>
  conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC
QED

Resume m2v_pull_step[promoted_mload_carry]:
  `in_promoted_region fn (se with vs_inst_idx := SUC s.vs_inst_idx) =
      in_promoted_region fn s` by simp[Abbr `se`, FUN_EQ_THM, in_promoted_region_def, update_var_def] >>
  `step_taint i s se tn =
    tn with t_var := tn.t_var |+ (out,mem_word_taint tn.t_mem (w2n a))` by
    simp[Abbr `se`, m2v_mload_taint, set_var_taint_def] >>
  `lookup_var pvar t = SOME y` by
    (qpat_x_assum `step_inst fuel C' j t = OK te` mp_tac >>
     Cases_on `lookup_var pvar t` >>
     simp[Abbr `j`, step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def] >>
     disch_then (mp_tac o Q.AP_TERM `lookup_var out`) >> simp[lookup_var_update]) >>
  `step_taint j t te tg = tg with t_var := tg.t_var |+ (out,op_taint tg (Var pvar))` by
    simp[Abbr `j`, step_taint_def, mem_taint_def, step_writes_def, written_taint_def,
         source_memory_write_ranges_def, range_bytes_def, out_taint_def, new_site_bytes_def,
         store_taint_def, imm_taint_def, adopt_reset_def, set_var_taint_def, update_var_def,
         taint_component_equality, EXTENSION, FLOOKUP_DEF, SF CONJ_ss, eval_operand_def] >>
  rpt conj_tac
  >- (fs[Abbr `se`, mload_def, update_var_def] >> first_assum ACCEPT_TAC)
  >- (`(update_var out y t with vs_vars :=
          DRESTRICT (update_var out y t).vs_vars (COMPL (m2v_fresh_vars fn))) =
        update_var out y
          (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        simp[m2v_nonfresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [FLOOKUP_DRESTRICT] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC s.vs_inst_idx`) >>
      gvs[] >>
      drule_all taint_agree_update_var >>
      disch_then (qspec_then `out` mp_tac) >>
      disch_then (mp_tac o Q.INST [`n` |-> `SUC s.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >>
      simp[Abbr `se`, set_var_taint_def])
  >- (simp[Abbr `se`, update_var_preserves] >>
      mp_tac (Q.INST [`inst` |-> `i:instruction`, `next` |-> `i1:instruction`,
                      `t'` |-> `te:venom_state`] m2v_next_slots) >>
      simp[Abbr `j`, step_inst_non_invoke] >>
      impl_tac
      >- (conj_tac
          >- (qpat_x_assum `active_inst fn i1 _` mp_tac >>
              simp[active_inst_def, update_var_preserves]) >>
          simp[step_inst_base_opcode_eqs, eval_operand_def]) >>
      simp[])
  >- (fs[Abbr `se`, allocas_non_overlapping_def, update_var_preserves] >> first_assum ACCEPT_TAC)
  >- (simp[Abbr `se`, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> `ao' <> out` by metis_tac[] >>
      fs[lookup_var_def] >> metis_tac[])
  >- (simp[Abbr `se`, lookup_var_def, mload_def, update_var_def, FLOOKUP_UPDATE] >>
      rpt strip_tac >> `ao' <> out /\ pvar' <> out` by metis_tac[m2v_promo_list_in_fresh_vars] >>
      fs[lookup_var_def, mload_def, update_var_def, FLOOKUP_UPDATE] >> metis_tac[])
  >- (fs[Abbr `se`, update_var_preserves] >> first_assum ACCEPT_TAC)
  >- (gen_tac >> strip_tac >> Cases_on `v = out` >>
      simp[op_taint_def, FLOOKUP_UPDATE] >>
      fs[lookup_var_def, op_taint_def] >> metis_tac[])
  >- simp[]
  >- simp[]
  >- simp[]
  >> simp[Abbr `se`, lookup_var_def, update_var_def, FLOOKUP_UPDATE, op_taint_def] >>
  rpt strip_tac >> `ao' <> out /\ pvar' <> out` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  fs[lookup_var_def, op_taint_def] >> metis_tac[]
QED

Triviality m2v_supply_keeps_other_opcodes:
  i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE /\ i.inst_opcode <> RETURN ==>
  FST (m2v_rewrite_inst_supply promos su i) = [i]
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def]
QED

Resume m2v_pull_step[revert_forward]:
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  `!b. lookup_block s.vs_current_bb fn.fn_blocks = SOME b ==>
        get_instruction b s.vs_inst_idx = SOME i` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11] >>
  `get_instruction bb s.vs_inst_idx = SOME i` by simp[] >>
  `!inst. MEM inst bb.bb_instructions ==> inst_wf inst` by
    metis_tac[fn_inst_wf_def, lookup_block_MEM] >>
  drule_all revert_forward_window_shape >> strip_tac >>
  `i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE /\ i.inst_opcode <> RETURN` by
    (Cases_on `s.vs_inst_idx = j0` >- gvs[get_instruction_def] >>
     `s.vs_inst_idx < j0` by decide_tac >>
     qpat_assum `!m. i0 < m /\ m < j0 ==> _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     gvs[get_instruction_def]) >>
  `^(bnorm ``^m2v_Ti fn i``) = i` by simp[m2v_supply_keeps_other_opcodes] >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (fn th =>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_current_bb` th) >>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_inst_idx` th)) >> simp[]) >>
  `j = i` by
    (mp_tac (Q.INST [`fn` |-> `fn`, `i` |-> `i`, `s` |-> `s`,
                      `t` |-> `t`, `j` |-> `j`] m2v_active_supply_cursor) >>
     simp[instruction_component_equality]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `i.inst_opcode = ASSIGN` by
    (Cases_on `s.vs_inst_idx = j0` >- gvs[get_instruction_def, is_terminator_def] >>
     `s.vs_inst_idx < j0` by decide_tac >>
     qpat_assum `!m. i0 < m /\ m < j0 ==> _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     gvs[get_instruction_def]) >>
  mp_tac (Q.INST [`lbl` |-> `s.vs_current_bb`, `k` |-> `s.vs_inst_idx`]
    m2v_inst_names_not_fresh) >>
  impl_tac >- simp[] >> strip_tac >>
  `step_inst_base i t = OK te` by fs[step_inst_non_invoke] >>
  `?value out y. i.inst_operands = [value] /\ i.inst_outputs = [out] /\
    eval_operand value t = SOME y` by
    (qpat_x_assum `step_inst_base i t = OK te` mp_tac >>
     simp[step_inst_base_opcode_eqs, AllCaseEqs()] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `!v. value = Var v ==> v NOTIN m2v_fresh_vars fn` by fs[] >>
  `eval_operand value tr = SOME y` by
    (simp[Abbr `tr`] >> mp_tac (Q.INST [`oper` |-> `value:operand`,
       `fresh` |-> `m2v_fresh_vars fn`, `s` |-> `t:venom_state`] m2v_eval_restricted) >> simp[]) >>
  `eval_operand value s <> NONE` by
    (mp_tac (Q.INST [`s` |-> `s:venom_state`, `t` |-> `tr:venom_state`,
      `op` |-> `value:operand`] lowerDloadPtrPhiTheory.eval_operand_definedness) >>
     impl_tac >- (drule taint_agree_labels >>
                   drule taint_agree_var_domain >> simp[lookup_var_def, FLOOKUP_DEF]) >>
     simp[]) >>
  `?se. step_inst_base i s = OK se` by
    (Cases_on `eval_operand value s` >- fs[] >> simp[step_inst_base_opcode_eqs]) >>
  pop_assum strip_assume_tac >>
  `step_inst fuel C i s = OK se` by simp[step_inst_non_invoke] >>
  `se.vs_current_bb = s.vs_current_bb /\ te.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  `~decode_stop G tn fn s` by
    (match_mp_tac m2v_rf_not_decode_stop >> BETA_TAC >>
     qexistsl_tac [`bb`, `i0`, `j0`, `rinst`, `p`, `rds`, `a`, `n`] >>
     simp[Abbr `tr`] >> first_assum ACCEPT_TAC) >>
  `?i1. active_inst fn i1 (se with vs_inst_idx := SUC s.vs_inst_idx) /\
    (j1 with inst_id := (^(bnorm ``^m2v_Ti fn i1``)).inst_id) = ^(bnorm ``^m2v_Ti fn i1``)` by
    (mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
        `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
        m2v_active_supply_next) >>
     impl_tac >- simp[] >> DISCH_THEN STRIP_ASSUME_TAC >> qexists_tac `i1` >> simp[]) >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac
  >- (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `se`, `fuel`]
       frame_reachable_while_next) >> simp[]) >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac
  >- (`op_prov G' value = op_prov G value` by (Cases_on `value` >> fs[op_prov_def]) >>
      `out NOTIN m2v_fresh_vars fn` by fs[] >>
      simp[step_prov_def, set_prov_def, out_prov_def, first_prov_def] >>
      Cases_on `op_prov G value` >> simp[FLOOKUP_UPDATE, FLOOKUP_DRESTRICT] >>
      gen_tac >> Cases_on `v = out` >> simp[]) >>
  conj_tac
  >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
      first_assum ACCEPT_TAC) >>
  DISJ2_TAC >> DISJ2_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV)
    (Q.INST [`j` |-> `i:instruction`] m2v_rf_assign_step)) >>
  rpt conj_tac
  >- (qexistsl_tac [`bb`, `i0`, `j0`, `rinst`, `p`, `rds`, `a`, `n`] >>
      simp[Abbr `tr`] >> first_assum ACCEPT_TAC) >>
  simp[] >> first_assum ACCEPT_TAC
QED

Resume m2v_pull_step[other_kept]:
  qpat_x_assum `fn' = _` SUBST_ALL_TAC >>
  qpat_x_assum `PG' = _` SUBST_ALL_TAC >>
  `^(bnorm ``^m2v_Ti fn i``) = i` by
    (match_mp_tac m2v_supply_kept >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  `j = i` by
    (qpat_assum `j.inst_id <> _ ==> _` mp_tac >>
     simp[] >> strip_tac >>
     qpat_assum `(j with inst_id := _) = _` mp_tac >>
     simp[instruction_component_equality]) >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `~decode_stop G tn fn s` by
    (strip_tac >>
     `decode_stop G' tg (^(bnorm ``^m2v_Tf fn``)) t` by
       (match_mp_tac (Q.INST [`i` |-> `i:instruction`, `j` |-> `i:instruction`,
          `PG'` |-> `PG:(num # num) option list`] m2v_pull_decode_stop) >>
        rpt conj_tac >~ [`(_ /\ _ /\ _) \/ _`]
        >- (disj1_tac >> rpt conj_tac >> fs[] >> first_assum ACCEPT_TAC) >>
        simp[] >> first_assum ACCEPT_TAC) >>
     fs[]) >>
  `t.vs_current_bb = s.vs_current_bb /\ t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (fn th =>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_current_bb` th) >>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_inst_idx` th)) >> simp[]) >>
  `step_inst_base i t = OK te` by
    (mp_tac (Q.SPECL [`fuel`, `C'`, `i`, `t`] step_inst_non_invoke) >> simp[]) >>
  Cases_on `i.inst_opcode = RETURNDATACOPY /\ in_revert_forward fn s`
  >- suspend "revert_forward_copy" >>
  Cases_on `i.inst_opcode = NOP` >- suspend "kept_nop" >>
  `~in_revert_forward fn s` by
    (strip_tac >> fs[in_revert_forward_def] >> `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,
               memSafeRunTheory.revert_forward_at_opcode, is_terminator_def, optionTheory.SOME_11]) >>
  suspend "kept_pair"
QED

Resume m2v_pull_step[revert_forward_copy]:
  qpat_x_assum `i.inst_opcode = RETURNDATACOPY /\ _` strip_assume_tac >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule active_inst_mem_fn_insts >> strip_tac >>
  `!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn` by
    metis_tac[m2v_fresh_not_in_operands] >>
  `?se. step_inst_base i s = OK se` by
    (drule_all taint_agree_restricted_returndatacopy_source_ok >> simp[]) >>
  pop_assum strip_assume_tac >>
  `step_inst fuel C i s = OK se` by simp[step_inst_non_invoke] >>
  `se.vs_current_bb = s.vs_current_bb /\ te.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[] >> strip_tac >>
  `i.inst_outputs = []` by
    (drule_all fn_inst_wf_MEM >> simp[inst_wf_def]) >>
  `?bb j0. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      get_instruction bb s.vs_inst_idx = SOME i /\ revert_forward_pair bb s.vs_inst_idx j0` by
    (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
     mp_tac (Q.INST [`inst` |-> `i:instruction`, `s` |-> `s:venom_state`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     impl_tac >- simp[] >> strip_tac >>
     qpat_x_assum `in_revert_forward fn s` mp_tac >>
     fs[in_revert_forward_def, revert_forward_at_def] >>
     disch_then (qx_choose_then `k` (DISJ_CASES_THEN ASSUME_TAC))
     >- (qexists_tac `k` >> simp[]) >>
     gvs[revert_forward_pair_def]) >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac >-
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `se`, `fuel`]
       frame_reachable_while_next) >> simp[]) >>
  simp[step_prov_def, set_prov_def, DRESTRICT_UNIV] >>
  conj_tac >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
                first_assum ACCEPT_TAC) >>
  disj2_tac >> disj2_tac >>
  mp_tac (Q.INST [`i` |-> `i:instruction`, `j` |-> `i:instruction`,
      `bb` |-> `bb:basic_block`, `j0` |-> `j0:num`, `vs` |-> `vs:venom_state`,
      `fn` |-> `fn:ir_function`, `s` |-> `s:venom_state`, `t` |-> `t:venom_state`]
    (CONV_RULE (DEPTH_CONV BETA_CONV) m2v_rf_copy_step)) >>
  fs[] >> impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> simp[]
QED

Triviality m2v_nop_taint:
  i.inst_opcode = NOP /\ i.inst_outputs = [] ==>
  step_taint i s s tn = tn
Proof
  `new_site_bytes s s = {}` by
    (simp[new_site_bytes_def, EXTENSION, FLOOKUP_DEF] >> metis_tac[]) >>
  simp[taint_component_equality, step_taint_def, mem_taint_def, step_writes_def,
       source_memory_write_ranges_def, range_bytes_def, written_taint_def,
       set_var_taint_def, adopt_reset_def, store_taint_def, imm_taint_def,
       DRESTRICT_UNIV] >>
  strip_tac >> rpt (CASE_TAC >> simp[])
QED

Resume m2v_pull_step[kept_nop]:
  `i.inst_outputs = []` by
    (`inst_wf i` by metis_tac[m2v_row8_source_facts, active_inst_mem_fn_insts, fn_inst_wf_MEM] >>
     pop_assum mp_tac >>
     qpat_assum `i.inst_opcode = NOP` (fn th => REWRITE_TAC [inst_wf_def, th]) >>
     simp[]) >>
  `te = t` by
    (qpat_x_assum `step_inst_base i t = OK te` mp_tac >> simp[step_inst_base_opcode_eqs]) >>
  qpat_x_assum `te = t` SUBST_ALL_TAC >>
  `step_inst fuel C i s = OK s` by simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >>
  mp_tac (Q.INST [`u` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `t with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[] >> strip_tac >>
  `frame_reachable_while F (\G tn fn i s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn i1 (s with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`F`, `\G tn fn i s. ~decode_stop G tn fn s`, `vs`,
       `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `i1`, `s`, `s`, `fuel`]
       frame_reachable_while_next) >>
     simp[step_prov_def, set_prov_def, DRESTRICT_UNIV, m2v_nop_taint]) >>
  `~in_revert_forward fn s` by
    (match_mp_tac (Q.INST [`i` |-> `i:instruction`] m2v_revert_not_at_nonendpoint) >> simp[]) >>
  `~(?bb a z. lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       revert_forward_pair bb a z /\ a < SUC s.vs_inst_idx /\ SUC s.vs_inst_idx <= z)` by
    (mp_tac (Q.INST [`s` |-> `s:venom_state`, `s1` |-> `s with vs_inst_idx := SUC s.vs_inst_idx`]
       m2v_revert_window_next) >>
     impl_tac >- (conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
     simp[]) >>
  qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i1`, `s with vs_inst_idx := SUC s.vs_inst_idx`] >>
  simp[step_prov_def, set_prov_def, DRESTRICT_UNIV, m2v_nop_taint] >>
  conj_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
  disj1_tac >> rpt conj_tac >>
  fs[in_promoted_region_def, lookup_var_def, mload_def, allocas_non_overlapping_def]
  >- (qpat_assum `taint_agree _ _ _ tn s _`
        (mp_tac o Q.INST [`n` |-> `SUC s.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >> simp[])
  >- (rpt strip_tac >>
      `get_instruction bb s.vs_inst_idx = SOME i` by
        (`ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
         metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]) >>
      irule m2v_pvars_set_update_idx >>
      qpat_assum `!bb. lookup_block _ _ = SOME bb ==> m2v_pvars_set _ bb _ _`
        (qspec_then `bb` (fn th =>
           qpat_assum `lookup_block _ _ = SOME bb` (assume_tac o MATCH_MP th))) >>
      mp_tac (Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `t`, `t`, `fuel`, `C'`, `i`]
        m2v_pvars_set_preserved_step) >> fs[get_instruction_def]) >>
  first_assum ACCEPT_TAC
QED

Triviality m2v_kept_pointer_format:
  inst_wf i /\ ~is_terminator i.inst_opcode /\ m2v_is_pointer_use v i /\ MEM (Var v) i.inst_operands ==>
  (i.inst_opcode = MLOAD /\ i.inst_operands = [Var v]) \/ (i.inst_opcode = MSTORE /\ ?x. i.inst_operands = [Var v;x])
Proof
  simp[m2v_is_pointer_use_def, inst_wf_def, is_terminator_def, AllCaseEqs()] >>
  rpt strip_tac >> gvs[LENGTH_EQ_1, LENGTH_EQ_NUM_compute, is_terminator_def]
QED

Triviality m2v_kept_excludes_promo:
  fn_inst_wf fn /\ ssa_form fn /\ MEM i (fn_insts fn) /\ ~is_terminator i.inst_opcode /\
  MEM (v,p,32) (m2v_promo_list fn) /\ MEM (Var v) i.inst_operands /\
  FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i] ==> F
Proof
  strip_tac >> `inst_wf i` by metis_tac[fn_inst_wf_MEM] >>
  qmatch_asmsub_abbrev_tac `m2v_rewrite_inst_supply ps _ _` >>
  Cases_on `FIND (\(ao,p,sz). MEM (Var ao) i.inst_operands) ps`
  >- (gvs[FIND_NONE_EVERY, EVERY_MEM] >> first_x_assum drule >> simp[]) >>
  PairCases_on `x` >> gvs[Abbr `ps`] >> drule FIND_P >> simp[] >> strip_tac >>
  `MEM (x0,x1,x2) (m2v_promo_list fn)` by metis_tac[FIND_MEM] >>
  `m2v_is_pointer_use v i /\ m2v_is_pointer_use x0 i` by metis_tac[m2v_promo_list_can_promote, m2v_root_use] >>
  `x0 = v` by metis_tac[m2v_kept_pointer_format, operand_11, CONS_11] >>
  `x2 = 32` by metis_tac[m2v_promo_list_ao_unique] >>
  drule_all m2v_kept_pointer_format >> strip_tac >>
  gvs[m2v_rewrite_inst_supply_def, m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  qpat_x_assum `_ = i` (mp_tac o Q.AP_TERM `\j. j.inst_opcode`) >> simp[]
QED

Triviality m2v_guarded_arguments:
  !Q vs C stk PG G tn fn i s. frame_reachable_while F Q vs C stk PG G tn fn i s ==>
    Q = ^m2v_Q /\ ptr_run_ok F lo C vs ==> ?oms om.
      origin_frame_reachable vs C stk PG G tn fn i s oms om /\
      argument_frame (dyn_site C vs) stk oms PG om /\ argument_stack (dyn_site C vs) stk oms
Proof
  ho_match_mp_tac frame_reachable_while_strongind >> rpt conj_tac
  >- (simp[argument_frame_def, argument_origins_def, param_sites_def, argument_stack_def] >>
      rpt strip_tac >> qexists_tac `FEMPTY` >> simp[] >> metis_tac[origin_frame_reachable_entry])
  >- (rpt strip_tac >> gvs[mode_step_taint_def] >>
      `i.inst_opcode = DALLOCA ==> !tag site. origin_out PG om i s' = SOME (tag,site) ==> dyn_site C vs site` by
        (rpt strip_tac >> gvs[origin_out_dalloca, dyn_site_def] >>
         metis_tac[frame_reachable_dalloca, frame_reachable_while_unrestricted,
           ptr_run_ok_def, resolved_dalloca_output, allocas_below_fmp_def,
           ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp]) >>
      metis_tac[argument_frame_step, origin_frame_reachable_next])
  >- (rpt strip_tac >> metis_tac[argument_frame_entry, origin_frame_reachable_block])
  >- (rpt strip_tac >> simp[argument_stack_def] >>
      metis_tac[argument_frame_call, origin_frame_current_map, origin_frame_reachable_call]) >>
  rpt strip_tac >> res_tac >> gvs[argument_stack_def, argument_frame_def] >>
  metis_tac[argument_origins_restrict, origin_frame_reachable_ret]
QED

Theorem m2v_guarded_arguments_where:
  !Q vs C stk PG G tn fn i s. frame_reachable_while F Q vs C stk PG G tn fn i s ==>
    Q = ^m2v_Q /\ ^m2v_src_ok_back /\ src_ok s /\
    ptr_run_where src_ok F lo C vs ==> ?oms om.
      origin_frame_reachable vs C stk PG G tn fn i s oms om /\
      argument_frame (dyn_site C vs) stk oms PG om /\ argument_stack (dyn_site C vs) stk oms
Proof
  cheat
QED

val m2v_local_roots = ``\fn (om:string |-> frame_origin # num # num). !v aid site.
  wf_function fn /\ aid IN m2v_promoted_ids fn /\ FLOOKUP om v = SOME (OriginLocal aid,site) ==>
  ?a. MEM a (fn_insts fn) /\ a.inst_id = aid /\ a.inst_opcode = ALLOCA /\
      a.inst_outputs = [v] /\ m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v)``

Triviality m2v_origin_local_roots:
  ^(bnorm ``!vs C stk PG G tn fn i s oms om.
    origin_frame_reachable vs C stk PG G tn fn i s oms om ==>
    ^m2v_local_roots fn om /\ LIST_REL (\f m. ^m2v_local_roots f.cf_fn m) stk oms``)
Proof
  ho_match_mp_tac origin_frame_reachable_ind >> rpt conj_tac
  >- simp[]
  >- (rpt strip_tac >> gvs[] >> drule origin_step_lookup >> strip_tac >- metis_tac[] >>
      Cases_on `i.inst_opcode = ALLOCA`
      >- (gvs[origin_out_alloca, m2v_promoted_ids_def] >>
          metis_tac[wf_fn_inst_id_inj, active_inst_mem_fn_insts, CONS_11]) >>
      Cases_on `i.inst_opcode = DALLOCA` >- gvs[origin_out_dalloca] >>
      Cases_on `i.inst_opcode = PARAM` >- gvs[origin_out_param] >>
      drule_all origin_out_inherited >> strip_tac >> gvs[origin_op_some] >>
      `m2v_is_pointer_use v' i` by metis_tac[m2v_root_use, active_inst_mem_fn_insts] >>
      gvs[m2v_is_pointer_use_def])
  >- (rpt strip_tac >> gvs[origin_entry_def] >>
      Cases_on `lookup_block s'.vs_current_bb fn.fn_blocks` >> gvs[] >>
      drule origin_phis_lookup >> strip_tac >- metis_tac[] >>
      gvs[origin_phi_some, origin_op_some] >>
      `m2v_is_pointer_use v' inst` by
        metis_tac[resolve_phi_MEM_el, lookup_block_MEM, MEM_fn_insts, m2v_root_use] >>
      gvs[m2v_is_pointer_use_def])
  >- simp[] >>
  rpt strip_tac >> gvs[FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[]
QED

val m2v_kept_access_statement = bnorm ``
  !vs C D stk PG G tn fn i s su.
    o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
    o1_initial_state_ok vs /\ src_inv_of F o2_ptr_ok D C vs /\
    EVERY m2v_promotable_wf C.ctx_functions /\
    EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~in_revert_forward fn s /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> INVOKE /\
    FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i] ==>
    !off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk``

Theorem m2v_kept_access_disjoint[local]:
  ^m2v_kept_access_statement
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >> drule_then assume_tac frame_reachable_while_unrestricted >>
  `?lo. ptr_run_ok F lo C vs` by (fs[src_inv_of_def, ptr_discipline_of_run_ok] >> metis_tac[]) >>
  `lo <= vs.vs_alloca_next /\ access_ok lo G fn i s /\ (ctx_has_dalloca C ==> allocas_below_fmp s)` by
    (fs[ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  `allocas_from lo s /\ EVERY (\f. allocas_from lo f.cf_state) stk` by
    (drule ld_frame_reachable_allocas_floor >> disch_then (qspec_then `lo` mp_tac) >> simp[allocas_from_def] >> metis_tac[]) >>
  Cases_on `off + len <= lo`
  >- (simp[GSPECIFICATION, EXISTS_MEM, in_promoted_region_def] >>
      strip_tac >> fs[EVERY_MEM, allocas_from_def] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS, arithmeticTheory.NOT_LESS]) >>
  `len <> 0` by decide_tac >>
  `?v a n. FLOOKUP G v = SOME (a,n) /\ MEM (Var v) i.inst_operands /\ a <= b /\ b < a+n` by
    (`?ops v a n. (mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops) /\
       ops.iao_ofst = Var v /\ FLOOKUP G v = SOME (a,n) /\ a <= off /\ off+len <= a+n` by
       (`lo < off + len` by decide_tac >> fs[access_ok_def, MEM_APPEND] >>
        qpat_x_assum `~in_revert_forward _ _ ==> _` mp_tac >> simp[] >> strip_tac >> metis_tac[]) >>
     qexistsl_tac [`v`, `a`, `n`] >> simp[] >>
     `MEM (Var v) i.inst_operands` by metis_tac[ld_descriptor_offset_operand] >> simp[] >> decide_tac) >>
  CCONTR_TAC >> reverse (pop_assum (strip_assume_tac o SIMP_RULE (srw_ss())
    [GSPECIFICATION, EXISTS_MEM, in_promoted_region_def]))
  >- (rename1 `FLOOKUP f.cf_state.vs_allocas aid = SOME (pb,32)` >> drule_all m2v_saved_promoted_no_escape >>
      strip_tac >> `pb + 32 <= a \/ a+n <= pb` by metis_tac[] >> decide_tac) >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME (pb,32)` >> drule m2v_guarded_arguments >>
  disch_then (qspec_then `lo` mp_tac) >> (impl_tac >- simp[]) >> strip_tac >>
  drule_all origin_frame_current_lookup >> strip_tac >>
  drule frameOriginHistoryTheory.origin_frame_has_joint_history >> strip_tac >>
  `frame_cache_separated stk s` by
    metis_tac[joint_reachable_cache_separated, frameJointTransitionTheory.joint_config_reachable_def] >>
  `(?id. tag = OriginLocal id) \/ incoming_argument stk oms (a,n) \/ dyn_site C vs (a,n)` by
    (fs[argument_frame_def, argument_origins_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac
  >- (gvs[] >> `FLOOKUP s.vs_allocas id = SOME (a,n)` by metis_tac[origin_frame_current_cache] >>
      `id = aid` by metis_tac[frame_cache_separated_local, alloca_inv_byte_unique] >> gvs[] >>
      `!f. MEM f C.ctx_functions ==> wf_function f /\ fn_inst_wf f /\ ssa_form f` by
        metis_tac[m2v_row8_source_facts] >>
      `raw_reachable vs C fn i s` by metis_tac[frame_reachable_raw, EVERY_MEM] >>
      drule raw_reachable_members >> strip_tac >>
      `alloca_bridge fn s` by metis_tac[m2v_raw_alloca_bridge, src_inv_of_def] >>
      `?root. MEM root (fn_insts fn) /\ root.inst_id = aid /\ root.inst_opcode = ALLOCA /\
         root.inst_outputs = [v] /\ m2v_can_promote_alloca v (dfg_get_uses (dfg_build_function fn) v)` by
        metis_tac[m2v_origin_local_roots] >>
      `?p sz. MEM (v,p,sz) (m2v_promo_list fn)` by metis_tac[m2v_root_in_promo_list] >>
      `sz = 32` by metis_tac[alloca_bridge_entry_sz] >> gvs[] >>
      metis_tac[m2v_kept_excludes_promo])
  >- (fs[incoming_argument_def] >>
      `a+n <= pb` by metis_tac[origin_frame_saved_cache, frame_cache_current_saved_disjoint] >> decide_tac) >>
  fs[dyn_site_def, allocas_below_fmp_def] >>
  `pb + 32 <= w2n vs.vs_initial_fmp` by
    metis_tac[ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp] >> decide_tac
QED

Triviality m2v_step_taint_restriction:
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  (!v. MEM v i.inst_outputs ==> v NOTIN fresh) ==>
  step_taint i
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh))
    (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh))
    (tg with t_var := DRESTRICT tg.t_var (COMPL fresh)) =
  (step_taint i t te tg) with t_var :=
    DRESTRICT (step_taint i t te tg).t_var (COMPL fresh)
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  qabbrev_tac `gr = tg with t_var := DRESTRICT tg.t_var (COMPL fresh)` >>
  `!op. MEM op i.inst_operands ==>
      eval_operand op tr = eval_operand op t /\ op_taint gr op = op_taint tg op` by
    (rpt strip_tac >> Cases_on `op` >>
     simp[Abbr `tr`, Abbr `gr`, op_taint_def, FLOOKUP_DRESTRICT] >>
     metis_tac[m2v_eval_restricted]) >>
  `source_memory_write_ranges i tr = source_memory_write_ranges i t` by
    (irule o1ContractCfgNormTheory.supply_write_ranges_cong >>
     simp[Abbr `tr`, m2v_eval_restricted]) >>
  `gr.t_mem = tg.t_mem /\ gr.t_stor = tg.t_stor /\
   gr.t_trans = tg.t_trans /\ gr.t_imm = tg.t_imm` by simp[Abbr `gr`] >>
  `out_taint gr i tr = out_taint tg i t /\
   written_taint gr i tr = written_taint tg i t /\
   (!opc X. store_taint opc gr i tr X = store_taint opc tg i t X) /\
   imm_taint gr i tr = imm_taint tg i t` by
    (simp[out_taint_def, written_taint_def, store_taint_def, imm_taint_def] >>
     namedCases_on `i.inst_operands` ["", "a ops"] >> gvs[] >>
     namedCases_on `ops` ["", "b rest"] >> gvs[] >>
     namedCases_on `rest` ["", "c tail"] >> gvs[] >>
     Cases_on `tail` >> gvs[Abbr `gr`]) >>
  `!m. set_var_taint (DRESTRICT tg.t_var (COMPL fresh)) i.inst_outputs m =
       DRESTRICT (set_var_taint tg.t_var i.inst_outputs m) (COMPL fresh)` by
    (namedCases_on `i.inst_outputs` ["", "v rest"] >> simp[set_var_taint_def] >>
     Cases_on `rest` >>
     gvs[set_var_taint_def, INTER_COMM]) >>
  simp[step_taint_def, mem_taint_def, step_writes_def, new_site_bytes_def,
       taint_component_equality, Abbr `tr`, Abbr `gr`]
QED

Triviality m2v_kept_taint_window:
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_agree dyn D X (step_taint i s se tn) se
    (te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)) /\
  step_inst_base i s = OK se /\ step_inst_base i t = OK te /\
  i.inst_opcode <> INVOKE /\ taint_ok (source_fn:ir_function) tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  (!v. MEM v i.inst_outputs ==> v NOTIN fresh) /\
  (!b. b IN tg.t_mem /\ b IN window ==> b IN tn.t_mem \/ b IN X) /\
  (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) /\
  tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans /\
  tg.t_imm SUBSET tn.t_imm /\ dse_reads_none (X UNION COMPL window) i s ==>
  (!b. b IN (step_taint i t te tg).t_mem /\ b IN window ==>
       b IN (step_taint i s se tn).t_mem \/ b IN X) /\
  (!v. v NOTIN fresh ==>
       op_taint (step_taint i t te tg) (Var v) SUBSET
       op_taint (step_taint i s se tn) (Var v)) /\
  (step_taint i t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
  (step_taint i t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
  (step_taint i t te tg).t_imm SUBSET (step_taint i s se tn).t_imm
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  qabbrev_tac `ter = te with vs_vars := DRESTRICT te.vs_vars (COMPL fresh)` >>
  qabbrev_tac `gr = tg with t_var := DRESTRICT tg.t_var (COMPL fresh)` >>
  qabbrev_tac `Fr = X UNION COMPL window` >>
  `X SUBSET Fr` by simp[Abbr `Fr`] >>
  imp_res_tac taint_agree_hidden_mono >>
  `step_inst_base i tr = OK ter` by
    (simp[Abbr `tr`, Abbr `ter`] >> irule m2v_kept_restrict_step >> simp[]) >>
  `taint_below_free Fr gr tn` by
    (simp[Abbr `gr`, Abbr `Fr`, op_taint_def, FLOOKUP_DRESTRICT, SUBSET_DEF] >>
     rpt conj_tac
     >- metis_tac[]
     >- (rpt strip_tac >> Cases_on `v IN fresh` >> gvs[op_taint_def, SUBSET_DEF] >>
         metis_tac[])
     >> metis_tac[SUBSET_DEF]) >>
  mp_tac (Q.INST [`inst` |-> `i`, `t` |-> `tr`, `t'` |-> `ter`,
      `s'` |-> `se`, `tn'` |-> `gr`, `fn` |-> `source_fn`]
      (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_pair_kept_step_ghost)) >>
  impl_tac >- (simp[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
  `step_taint i tr ter gr = (step_taint i t te tg) with t_var :=
     DRESTRICT (step_taint i t te tg).t_var (COMPL fresh)` by
    (simp[Abbr `gr`, Abbr `tr`, Abbr `ter`] >>
     irule m2v_step_taint_restriction >> simp[]) >>
  simp[Abbr `Fr`, op_taint_def, FLOOKUP_DRESTRICT, SUBSET_DEF] >>
  rpt strip_tac >> metis_tac[]
QED

Triviality m2v_slot_bytes:
  alloca_bridge fn u /\ MEM (ao,pvar,32) (m2v_promo_list fn) /\
  lookup_var ao u = SOME addr /\ k < 32 ==>
  in_promoted_region fn u (w2n addr + k)
Proof
  strip_tac >> drule m2v_promo_list_inst_in_promoted_ids >> strip_tac >>
  simp[in_promoted_region_def] >> qexistsl_tac [`inst.inst_id`, `w2n addr`] >>
  simp[] >> metis_tac[alloca_bridge_entry]
QED

Triviality m2v_kept_promoted_word:
  step_inst_base i s = OK se /\
  (!k. k < 32 ==> w2n (addr:bytes32) + k NOTIN range_bytes (source_memory_write_ranges i s)) ==>
  mload (w2n addr) se = mload (w2n addr) s /\
  (!k. k < 32 /\ w2n addr + k IN tn.t_mem ==>
        w2n addr + k IN (step_taint i s se tn).t_mem)
Proof
  strip_tac >> conj_tac
  >- (simp[mload_def, GSYM read_memory_def] >> AP_TERM_TAC >>
      irule read_memory_eq_from_bytes >> rpt strip_tac >>
      irule step_inst_base_OK_byte_frame >>
      simp[] >> fs[range_bytes_def] >> metis_tac[]) >>
  simp[step_taint_def, mem_taint_def] >> rpt strip_tac >> disj1_tac >>
  mp_tac (Q.INST [`inst` |-> `i`, `s'` |-> `se`] step_writes_source_subset) >>
  rw[SUBSET_DEF] >> metis_tac[arithmeticTheory.ADD_COMM]
QED

val m2v_kept_pair_carry_statement = bnorm ``
  !vs C D C' fsup isup stk stk' PG G tn tg fn i s t se te.
    ^m2v_hyps /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    active_inst fn i s /\ ~decode_stop G tn fn s /\
    ~in_revert_forward fn s /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> ALLOCA /\
    ^m2v_Ti fn i = i /\
    step_inst_base i s = OK se /\ step_inst_base i t = OK te /\
    (!off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN ^m2v_promoted_bytes fn s stk) /\
    ^m2v_taint_rel (ctx_has_dalloca C) D (^m2v_promoted_bytes fn s stk)
      (step_taint i s se tn) fn se te ==>
    !i1 G1.
      frame_reachable_while F ^m2v_Q vs C stk PG G1 (step_taint i s se tn) fn i1
        (se with vs_inst_idx := SUC s.vs_inst_idx) ==>
      ^m2v_pair vs C D stk stk' PG G1 (step_taint i s se tn) (step_taint i t te tg) fn i1
        (se with vs_inst_idx := SUC s.vs_inst_idx)
        (te with vs_inst_idx := SUC t.vs_inst_idx)``

(* For the step row these two serve in place of wide forms of
   ld_frame_reachable_read_byte_window and m2v_kept_access_disjoint. *)
Theorem ld_frame_reachable_access_read_byte_window_where:
  frame_reachable_while F ^m2v_Q vs C stk PG G tn fn inst s /\
  ^m2v_src_ok_back /\ src_ok s /\
  vs.vs_allocas = FEMPTY /\ ptr_run_where src_ok F lo C vs /\
  ~in_revert_forward fn s /\ access_ok lo G fn inst s /\
  MEM (off,len) (source_memory_read_ranges inst s) /\
  off <= i /\ i < off + len ==>
  i < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i)
Proof
  strip_tac >> irule ld_frame_reachable_access_read_byte_window_from_sites >>
  goal_assum (drule_at (Pos hd)) >> goal_assum (drule_at Any) >> simp[] >>
  drule ld_guarded_frame_sites_where >> simp[] >>
  disch_then (qspecl_then [`src_ok`,`lo`] mp_tac) >>
  fs[o2ConcretizeCutScratchTheory.ptr_run_where_def] >> metis_tac[]
QED


Theorem m2v_kept_pair_carry[local]:
  ^m2v_kept_pair_carry_statement
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `window = {b | b < s.vs_alloca_next \/
    ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b}` >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    metis_tac[m2v_row8_source_facts] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `(!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
   (!v. MEM v i.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `s.vs_allocas = se.vs_allocas /\ s.vs_alloca_next = se.vs_alloca_next` by
    metis_tac[step_inst_base_preserves_alloca_fields] >>
  `s.vs_initial_fmp = se.vs_initial_fmp` by
    metis_tac[ctxLookupAgreeHelpersTheory.step_inst_base_initial_fmp] >>
  `vs.vs_allocas = FEMPTY /\ ?lo. ptr_discipline_of F o2_ptr_ok lo C vs` by
    (fs[o1_initial_state_ok_def, src_inv_of_def] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `taint_ok fn tn i s` by
    (fs[taintAgreeReadWindowTheory.ptr_discipline_of_def, ptr_state_ok_def] >> metis_tac[]) >>
  `dse_reads_none (X UNION COMPL window) i s` by
    (rpt gen_tac >> strip_tac >>
     `i' < s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= i'` by
       (irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`]
          taintAgreeReadWindowTheory.ld_frame_reachable_read_byte_window) >>
        rpt (first_assum (irule_at Any)) >> simp[] >>
        qexistsl_tac [`lo`, `o2_ptr_ok`] >> simp[]) >>
     simp[Abbr `window`] >> metis_tac[MEM_APPEND]) >>
  mp_tac (Q.INST [`dyn` |-> `ctx_has_dalloca C`, `source_fn` |-> `fn`,
       `fresh` |-> `m2v_fresh_vars fn`] m2v_kept_taint_window) >>
  impl_tac >- (fs[Abbr `window`] >> metis_tac[]) >>
  strip_tac >>
  `^(bnorm ``^m2v_promoted_bytes fn
      (se with vs_inst_idx := SUC s.vs_inst_idx) stk``) = X` by
    simp[Abbr `X`, in_promoted_region_def] >>
  `!v. ~MEM v i.inst_outputs ==>
       lookup_var v se = lookup_var v s /\ lookup_var v te = lookup_var v t` by
    metis_tac[step_inst_preserves_non_output, step_inst_non_invoke] >>
  `!ao p sz. MEM (ao,p,sz) (m2v_promo_list fn) ==> ~MEM ao i.inst_outputs` by
    metis_tac[m2v_promo_list_is_alloca, ssa_alloca_output_unique, MEM] >>
  `!ao p sz. MEM (ao,p,sz) (m2v_promo_list fn) ==> ~MEM p i.inst_outputs` by
    metis_tac[m2v_promo_list_in_fresh_vars] >>
  `se.vs_current_bb = s.vs_current_bb` by
    metis_tac[step_inst_non_invoke, venomInstProofsTheory.step_preserves_control_flow] >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (qpat_assum `taint_agree _ _ _ tn s _`
       (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_inst_idx` o MATCH_MP taint_agree_frame) >>
     simp[]) >>
  `!addr:bytes32. (!k. k < 32 ==> w2n addr + k IN X) ==>
      mload (w2n addr) se = mload (w2n addr) s /\
      mem_word_taint tn.t_mem (w2n addr) SUBSET
        mem_word_taint (step_taint i s se tn).t_mem (w2n addr)` by
    (gen_tac >> strip_tac >> simp[mem_word_taint_def, SUBSET_DEF] >>
     mp_tac m2v_kept_promoted_word >>
     impl_tac >- (fs[range_bytes_def, MEM_APPEND] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
     simp[]) >>
  `!f. MEM f C.ctx_functions ==> wf_function f /\ ssa_form f` by
    metis_tac[m2v_row8_source_facts] >>
  `EVERY wf_function C.ctx_functions` by fs[EVERY_MEM] >>
  `raw_reachable vs C fn i s /\
   EVERY (\f. raw_reachable vs C f.cf_fn f.cf_inst f.cf_state) stk` by
    metis_tac[frame_reachable_while_unrestricted, frame_reachable_raw,
              frame_reachable_saved_raw] >>
  `alloca_bridge fn s /\ !f. MEM f stk ==> alloca_bridge f.cf_fn f.cf_state` by
    (fs[EVERY_MEM, src_inv_of_def] >>
     metis_tac[m2v_raw_alloca_bridge]) >>
  `!ao p addr. MEM (ao,p,32) (m2v_promo_list fn) /\ lookup_var ao s = SOME addr ==>
       !k. k < 32 ==> w2n addr + k IN X` by
    (simp[Abbr `X`] >> metis_tac[m2v_slot_bytes, arithmeticTheory.ADD_COMM]) >>
  `!f ao p addr. MEM f stk /\ MEM (ao,p,32) (m2v_promo_list f.cf_fn) /\
        lookup_var ao f.cf_state = SOME addr ==>
      mload (w2n addr) se = mload (w2n addr) s /\
      mem_word_taint tn.t_mem (w2n addr) SUBSET
        mem_word_taint (step_taint i s se tn).t_mem (w2n addr)` by
    (rpt strip_tac >> first_x_assum (qspec_then `addr` mp_tac) >>
     simp[Abbr `X`, EXISTS_MEM] >> metis_tac[m2v_slot_bytes, arithmeticTheory.ADD_COMM]) >>
  `!p. ~MEM p i.inst_outputs ==>
       op_taint (step_taint i t te tg) (Var p) = op_taint tg (Var p)` by
    simp[step_taint_def, op_taint_def, ptrTaintCleanTheory.set_var_taint_lookup] >>
  simp[lookup_var_def, allocas_non_overlapping_def, Abbr `window`] >>
  fs[GSYM lookup_var_def] >>
  rpt conj_tac
  >- (irule LIST_REL_MEM_MONO >> first_assum (irule_at Any) >>
      gen_tac >> PairCases_on `x` >> simp[MEM_ZIP] >> rpt strip_tac >>
      imp_res_tac LIST_REL_LENGTH >> gvs[MEM_ZIP] >>
      `MEM (EL n stk) stk` by metis_tac[EL_MEM]
      >- (qexistsl_tac [`saved`, `saved_tg`] >> simp[] >>
                   fs[SUBSET_DEF] >> metis_tac[]) >>
      fs[mem_word_taint_def, word_agree_except_def, SUBSET_DEF] >>
      metis_tac[])
  >- (drule taint_agree_inst_idx >> simp[])
  >- (rpt strip_tac >> irule m2v_pvars_set_update_idx >>
      `get_instruction bb s.vs_inst_idx = SOME i` by
        (fs[wf_function_def] >>
         metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,
                   optionTheory.SOME_11]) >>
      `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i) = [i]` by
        (qspecl_then [`fn`, `isup fn i`, `isup fn i`, `i`] strip_assume_tac
           m2v_rewrite_supply_cursor >> gvs[is_terminator_def]) >>
      mp_tac (Q.SPECL [`fn`, `bb`, `s.vs_inst_idx`, `t`, `te`, `0`, `C'`, `i`]
        m2v_pvars_set_preserved_step) >>
      simp[step_inst_non_invoke] >> fs[get_instruction_def] >>
      metis_tac[m2v_kept_excludes_promo])
  >- fs[allocas_non_overlapping_def]
  >- metis_tac[]
  >- (rpt strip_tac >> res_tac >>
      fs[word_agree_except_def, mem_word_taint_def, SUBSET_DEF] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `!b. b IN (step_taint i t te tg).t_mem /\ _ ==> _`
        (qspec_then `b` mp_tac) >>
      simp[Abbr `X`, in_promoted_region_def])
  >- (rpt strip_tac >> res_tac >> metis_tac[SUBSET_TRANS])
QED

val m2v_kept_pair_carry_upto_statement =
  let val (xs, body) = strip_forall m2v_kept_pair_carry_statement
  in list_mk_forall (xs @ [``lo:num``, ``n:num``],
       subst [``src_inv_of F o2_ptr_ok D C vs`` |->
              ``o2_safe_cut D lo n C vs /\ gas_cut n vs s``] body)
  end;

Theorem m2v_kept_pair_carry_upto:
  ^m2v_kept_pair_carry_upto_statement
Proof
  cheat
QED

val _ =
  app (fn tm =>
    if null (free_vars tm) then ()
    else raise Fail ("Unbound variables in kept Mem2Var statement: " ^ term_to_string tm))
    [m2v_kept_access_statement, m2v_kept_restrict_step_statement,
     m2v_kept_pair_carry_statement]

(* dse_pair_kept_base_empty_allocas (o2DsePair) before the n-th reading. *)
Theorem dse_pair_kept_base_empty_allocas_upto:
    frame_reachable_while F (\G tn fn inst s. ~decode_stop G tn fn s)
      vs C stk PG G tn fn inst s /\
    ~decode_stop G tn fn s /\
    o1_ctx_shape_at ShapeO2 C /\ vs.vs_allocas = FEMPTY /\
    o2_safe_cut D lo n C vs /\ gas_cut n vs s /\ dead_wf D /\
    inst.inst_opcode <> INVOKE /\
    taint_agree (ctx_has_dalloca C) D Fr tn s t /\
    dse_reads_none Fr inst s /\ step_inst_base inst s = r /\ terminates r ==>
    (!s'. r = OK s' ==>
          ?t'. step_inst_base inst t = OK t' /\
               taint_agree (ctx_has_dalloca C) D Fr (step_taint inst s s' tn) s' t') /\
    (!ret s'. r = IntRet ret s' ==>
          ?t'. step_inst_base inst t = IntRet ret t' /\
               taint_agree (ctx_has_dalloca C) D Fr tn s' t') /\
    (!s'. r = Halt s' ==>
          ?t'. step_inst_base inst t = Halt t' /\
               dead_result_rel D (Halt s') (Halt t')) /\
    (!a s'. r = Abort a s' ==>
          ?t'. step_inst_base inst t = Abort a t')
Proof
  cheat
QED

Resume m2v_pull_step[kept_pair]:
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  qabbrev_tac `ter = te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i) = [i]` by
    (qspecl_then [`fn`, `isup fn i`, `isup fn i`, `i`] strip_assume_tac
       m2v_rewrite_supply_cursor >> gvs[is_terminator_def]) >>
  `!off len b.
      MEM (off,len) (source_memory_read_ranges i s ++ source_memory_write_ranges i s) /\
      off <= b /\ b < off + len ==> b NOTIN X` by
    (simp[Abbr `X`] >>
     mp_tac (Q.SPECL [`vs`, `C`, `D`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`,
                     `(isup:ir_function -> instruction -> ir_supply) fn i`] m2v_kept_access_disjoint) >>
     impl_tac >- fs[] >> simp[]) >>
  `dse_reads_none X i s` by (rpt strip_tac >> metis_tac[MEM_APPEND]) >>
  `!e. step_inst_base i s <> Error e` by
    (match_mp_tac m2v_pull_source_progress >>
     rpt conj_tac >> fs[Abbr `X`, Abbr `tr`] >> first_assum ACCEPT_TAC) >>
  `terminates (step_inst_base i s)` by
    (Cases_on `step_inst_base i s` >> fs[passSimulationDefsTheory.terminates_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `(!v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. MEM v i.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `step_inst_base i tr = OK ter` by
    (simp[Abbr `tr`, Abbr `ter`] >> irule m2v_kept_restrict_step >> simp[]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `?se. step_inst_base i s = OK se /\
        taint_agree (ctx_has_dalloca C) D X (step_taint i s se tn) se ter` by
    (mp_tac (Q.INST [`inst` |-> `i:instruction`, `Fr` |-> `X:num set`,
        `r` |-> `step_inst_base i s`, `t` |-> `tr:venom_state`] dse_pair_kept_base_empty_allocas) >>
     impl_tac >- (fs[Abbr `tr`] >> metis_tac[arithmeticTheory.ADD_COMM, MEM_APPEND]) >>
     Cases_on `step_inst_base i s` >> gvs[passSimulationDefsTheory.terminates_def]) >>
  pop_assum strip_assume_tac >>
  `step_inst fuel C i s = OK se` by simp[step_inst_non_invoke] >>
  `se.vs_current_bb = s.vs_current_bb /\ te.vs_current_bb = t.vs_current_bb` by
    metis_tac[venomInstProofsTheory.step_preserves_control_flow] >>
  mp_tac (Q.INST [`u` |-> `se with vs_inst_idx := SUC s.vs_inst_idx`,
      `v` |-> `te with vs_inst_idx := SUC t.vs_inst_idx`, `j` |-> `j1:instruction`]
    m2v_active_supply_next) >>
  impl_tac >- simp[] >> strip_tac >>
  `frame_reachable_while F ^m2v_Q vs C stk PG (step_prov PG G i se)
      (step_taint i s se tn) fn i1 (se with vs_inst_idx := SUC s.vs_inst_idx)` by
    (mp_tac (Q.SPECL [`F`, `^m2v_Q`, `vs`, `C`, `stk`, `PG`, `G`, `tn`,
                     `fn`, `i`, `i1`, `s`, `se`, `fuel`] frame_reachable_while_next) >>
     simp[step_inst_non_invoke]) >>
  `first_prov G' i.inst_operands = first_prov G i.inst_operands` by
    (`!ops. (!op. MEM op ops ==> op_prov G' op = op_prov G op) ==>
           first_prov G' ops = first_prov G ops` by
       (Induct >> simp[first_prov_def] >> metis_tac[]) >>
     first_x_assum irule >> Cases_on `op` >>
     simp[op_prov_def] >> metis_tac[]) >>
  `out_prov PG G' i te = out_prov PG G i se` by
    (Cases_on `i.inst_opcode = DALLOCA` >- (
       `s.vs_fmp = t.vs_fmp /\ se.vs_fmp = te.vs_fmp` by
         (qpat_assum `taint_agree _ _ X tn s _`
            (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_fmp` o MATCH_MP taint_agree_frame) >>
          qpat_assum `taint_agree _ _ X (step_taint i s se tn) se ter`
            (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_fmp` o MATCH_MP taint_agree_frame) >>
          simp[Abbr `tr`, Abbr `ter`]) >>
       qpat_x_assum `step_inst_base i s = OK se` mp_tac >>
       qpat_x_assum `step_inst_base i t = OK te` mp_tac >>
       simp[step_inst_base_opcode_eqs, AllCaseEqs()] >>
       rpt strip_tac >> gvs[out_prov_def, lookup_var_update]) >>
     simp[out_prov_def]) >>
  qexistsl_tac [`stk`, `PG`, `step_prov PG G i se`, `step_taint i s se tn`,
                `fn`, `i1`, `se with vs_inst_idx := SUC s.vs_inst_idx`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- simp[] >> conj_tac >- simp[] >>
  conj_tac >-
    (simp[step_prov_def] >> gen_tac >>
     Cases_on `i.inst_outputs` >> simp[set_prov_def, DRESTRICT_UNIV] >>
     Cases_on `t'` >> Cases_on `out_prov PG G i se` >>
     Cases_on `v IN m2v_fresh_vars fn` >>
     simp[set_prov_def, FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >> fs[MEM] >> metis_tac[]) >>
  conj_tac >- (conj_tac >- (match_mp_tac m2v_step_taint_bound >> first_assum ACCEPT_TAC) >>
                first_assum ACCEPT_TAC) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac
  >- (match_mp_tac (Q.INST [`s` |-> `s:venom_state`] m2v_revert_window_next) >>
      conj_tac >- simp[] >> conj_tac >- simp[] >> conj_tac >> first_assum ACCEPT_TAC) >>
  mp_tac (Q.SPECL [`vs`, `C`, `D`, `C'`, `fsup`, `isup`, `stk`, `stk'`, `PG`,
                    `G`, `tn`, `tg`, `fn`, `i`, `s`, `t`, `se`, `te`]
    m2v_kept_pair_carry) >>
  impl_tac >- (fs[Abbr `ter`, Abbr `X`, Abbr `tr`] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qspecl_then [`i1`, `step_prov PG G i se`] mp_tac) >> simp[] >> strip_tac >>
  rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise m2v_pull_step

(* Before the n-th reading. *)
Theorem m2v_pull_step_upto:
  ^(m2v_pull_cut_row 1)
Proof
  cheat
QED

Triviality m2v_control_rewrite_kept:
  ~MEM (HD (FST (m2v_rewrite_inst_supply ps su i))).inst_opcode
    [ASSIGN; MSTORE] ==>
  HD (FST (m2v_rewrite_inst_supply ps su i)) = i
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def])
QED

Theorem m2v_pull_control_pair:
  ^(bnorm ``^m2v_hyps /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    ~MEM j.inst_opcode [ASSIGN; REVERT; MSTORE; RETURN] ==>
    j = i /\ ^m2v_pair vs C D stk stk' PG G tn tg fn i s t``)
Proof
  strip_tac
  >- (qpat_assum `(_ with inst_id := _) = _`
        (mp_tac o AP_TERM ``\u:instruction. u.inst_opcode``) >> simp[] >> strip_tac >>
      `^(bnorm ``^m2v_Ti fn i``) = i` by (irule m2v_control_rewrite_kept >> fs[]) >>
      gvs[instruction_component_equality] >> rpt conj_tac >> first_assum ACCEPT_TAC)
  >- (qpat_x_assum `j = i` SUBST_ALL_TAC >> fs[]) >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    (drule_then assume_tac frame_reachable_while_unrestricted >>
     conj_tac >- metis_tac[frame_reachable_functions_member] >>
     `EVERY wf_function C.ctx_functions` by
       fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[frameRawProjectionTheory.frame_reachable_raw,
               contextRawReachableTheory.raw_reachable_active]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `!u. MEM u bb.bb_instructions ==> inst_wf u` by metis_tac[fn_inst_wf_def, lookup_block_MEM] >>
  drule_all_then strip_assume_tac revert_forward_window_shape >>
  `i.inst_opcode = ASSIGN \/ i.inst_opcode = REVERT` by
    (Cases_on `s.vs_inst_idx = j0` >- gvs[get_instruction_def] >>
     `s.vs_inst_idx < j0` by decide_tac >>
     qpat_assum `!m. i0 < m /\ m < j0 ==> _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     gvs[get_instruction_def]) >>
  `^(bnorm ``^m2v_Ti fn i``) = i` by fs[m2v_supply_keeps_other_opcodes] >>
  qpat_assum `(_ with inst_id := _) = _`
    (mp_tac o AP_TERM ``\u:instruction. u.inst_opcode``) >> fs[]
QED

(* Static part only, as for m2v_promoted_store_no_prov_upto. *)
Theorem m2v_pull_control_pair_upto:
  ^(bnorm ``^m2v_cut_hyps /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    ~MEM j.inst_opcode [ASSIGN; REVERT; MSTORE; RETURN] ==>
    j = i /\ ^m2v_pair vs C D stk stk' PG G tn tg fn i s t``)
Proof
  cheat
QED

Triviality m2v_supply_nonphi_head:
  i.inst_opcode <> PHI ==>
  ?j js. FST (m2v_rewrite_inst_supply promos su i) = j::js /\ j.inst_opcode <> PHI
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def])
QED

Triviality m2v_supply_phi_prefix:
  !xs promos su.
    phi_prefix_length (FST (m2v_rewrite_insts_supply promos su xs)) =
      phi_prefix_length xs /\
    TAKE (phi_prefix_length xs) (FST (m2v_rewrite_insts_supply promos su xs)) =
      TAKE (phi_prefix_length xs) xs
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt gen_tac >>
  Cases_on `m2v_rewrite_inst_supply promos su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply promos su1 xs` >>
  rename1 `_ = (tail,su2)` >> simp[] >>
  Cases_on `h.inst_opcode = PHI`
  >- (`out = [h]` by
        (mp_tac (Q.INST [`i` |-> `h:instruction`, `promos` |-> `promos`, `su` |-> `su`]
           m2v_supply_keeps_other_opcodes) >> simp[]) >>
      first_x_assum (qspecl_then [`promos`, `su1`] mp_tac) >>
      simp[phi_prefix_length_def]) >>
  drule m2v_supply_nonphi_head >>
  disch_then (qspecl_then [`su`, `promos`] strip_assume_tac) >>
  gvs[phi_prefix_length_def]
QED

Triviality m2v_jump_reflect:
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_ok fn tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  MEM i.inst_opcode [JMP; JNZ; DJMP] /\
  step_inst_base i t = OK te ==>
  ?lbl. te = jump_to lbl t /\ step_inst_base i s = OK (jump_to lbl s)
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  `t.vs_labels = s.vs_labels` by
    (drule taint_agree_labels >> simp[Abbr `tr`]) >>
  irule passSharedTransferTheory.step_inst_base_jump_ok_transfer >>
  simp[] >> rpt strip_tac >>
  `op_taint tn op = {}` by
    (qpat_assum `MEM i.inst_opcode _` (strip_assume_tac o REWRITE_RULE [MEM]) >>
     qpat_assum `taint_ok fn tn i s`
       (mp_tac o Q.SPEC `op` o cj 1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  `eval_operand op s = eval_operand op tr` by metis_tac[taint_agree_operand_clean] >>
  `eval_operand op tr = eval_operand op t` by
    (qunabbrev_tac `tr` >> irule m2v_eval_restricted >> metis_tac[]) >>
  fs[]
QED

Triviality m2v_phi_restrict:
  !xs t t1.
    (!i v. MEM i xs ==> (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      v NOTIN fresh) /\
    eval_phis t xs = OK t1 ==>
    eval_phis (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) xs =
      OK (t1 with vs_vars := DRESTRICT t1.vs_vars (COMPL fresh))
Proof
  Induct >- simp[eval_phis_def] >>
  rpt gen_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >-
    (qpat_x_assum `eval_phis t (h::xs) = _` mp_tac >>
     simp[Once eval_phis_def] >>
     namedCases_on `eval_one_phi t h` ["", "out_word"] >> simp[] >>
     PairCases_on `out_word'` >>
     Cases_on `eval_phis t xs` >> simp[] >> strip_tac >>
     rename1 `eval_one_phi t h = SOME (out,x)` >>
     rename1 `eval_phis t xs = OK u` >>
     `eval_one_phi (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) h = SOME (out,x) /\
       out NOTIN fresh` by
       (qpat_assum `eval_one_phi t h = _`
          (strip_assume_tac o SIMP_RULE (srw_ss()) [eval_one_phi_def, AllCaseEqs()]) >>
        gvs[] >> drule_then assume_tac execEquivParamBaseTheory.resolve_phi_MEM >>
        `eval_operand val_op (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) =
            eval_operand val_op t` by (irule m2v_eval_restricted >> metis_tac[]) >>
        simp[eval_one_phi_def] >> metis_tac[MEM]) >>
     first_x_assum (qspecl_then [`t`, `u`] mp_tac) >>
     impl_tac >- metis_tac[MEM] >>
     strip_tac >> qpat_x_assum `update_var out x u = t1` (SUBST1_TAC o SYM) >>
     simp[Once eval_phis_def, update_var_def, DRESTRICT_FUPDATE,
       venom_state_component_equality]) >>
  gvs[eval_phis_def]
QED

Triviality m2v_phi_agree:
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  (!i v. MEM i xs ==> (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
    v NOTIN fresh) /\
  eval_phis t xs = OK t1 ==>
  ?s1. eval_phis s xs = OK s1 /\
    taint_agree dyn D X (tn with t_var := phis_taint s.vs_prev_bb tn xs) s1
      (t1 with vs_vars := DRESTRICT t1.vs_vars (COMPL fresh))
Proof
  strip_tac >>
  drule_then assume_tac taint_agree_labels >>
  drule_then assume_tac taint_agree_var_domain >>
  `s.vs_prev_bb = t.vs_prev_bb` by
    (drule taint_agree_frame >> disch_then (mp_tac o AP_TERM ``venom_state_vs_prev_bb``) >> simp[]) >>
  qspecl_then [`xs`, `COMPL fresh`, `s`, `t`, `t1`] mp_tac
    lowerDloadPtrPhiTheory.eval_phis_definedness >>
  impl_tac >- (simp[lookup_var_def, FLOOKUP_DEF, FDOM_DRESTRICT] >> metis_tac[]) >>
  strip_tac >>
  drule_all_then strip_assume_tac taint_agree_eval_phis >>
  qspecl_then [`xs`, `t`, `t1`] mp_tac m2v_phi_restrict >>
  impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  qexists_tac `s'` >> simp[] >> metis_tac[exec_result_11]
QED

Triviality m2v_supply_block_phis:
  ^(bnorm ``wf_function fn /\ s.vs_current_bb = t.vs_current_bb /\
    enters_block (^m2v_Tf fn) t t1 ==>
    ?bb bb' xs.
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      lookup_block t.vs_current_bb (^m2v_Tf fn).fn_blocks = SOME bb' /\
      xs = TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions /\
      xs = TAKE (phi_prefix_length bb'.bb_instructions) bb'.bb_instructions /\
      phi_prefix_length bb'.bb_instructions = phi_prefix_length bb.bb_instructions /\
      ?u. eval_phis t xs = OK u /\
          t1 = u with vs_inst_idx := phi_prefix_length bb.bb_instructions``)
Proof
  strip_tac >>
  Cases_on `lookup_block s.vs_current_bb fn.fn_blocks` >-
    (qspecl_then [`fn.fn_blocks`, `m2v_promo_list fn`, `fsup fn`]
       mp_tac m2v_supply_block_labels >>
     Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
     simp[] >> strip_tac >>
     fs[enters_block_def, m2v_transform_function_supply_raw_def,
        cfgTransformPropsTheory.lookup_block_NONE] >>
     metis_tac[lookup_block_label, lookup_block_MEM, MEM_MAP]) >>
  rename1 `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac)
    m2v_lookup_supply_block >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
  gvs[enters_block_def, m2v_transform_function_supply_raw_def] >>
  qspecl_then [`bb.bb_instructions`, `m2v_promo_list fn`, `sb`] strip_assume_tac
    m2v_supply_phi_prefix >>
  qspec_then `FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions)`
    (qspec_then `t` mp_tac o cj 1) lowerDloadPtrPhiTheory.phi_prefix_computations >>
  simp[] >> metis_tac[]
QED

Triviality m2v_phis_ghosts:
  !xs.
    (!i v. MEM i xs ==> (MEM (Var v) i.inst_operands \/ MEM v i.inst_outputs) ==>
      v NOTIN fresh) /\
    (!v. FLOOKUP H v = if v IN fresh then NONE else FLOOKUP G v) /\
    (!v. v NOTIN fresh ==> op_taint tg (Var v) SUBSET op_taint tn (Var v)) ==>
    (!v. FLOOKUP (phis_prov prev H xs) v =
         if v IN fresh then NONE else FLOOKUP (phis_prov prev G xs) v) /\
    (!v. op_taint (tg with t_var := phis_taint prev tg xs) (Var v) SUBSET
         if v IN fresh then op_taint tg (Var v)
         else op_taint (tn with t_var := phis_taint prev tn xs) (Var v))
Proof
  Induct >- (simp[phis_prov_def, phis_taint_def] >> rpt strip_tac >>
    Cases_on `v IN fresh` >> simp[]) >>
  strip_tac >> strip_tac >>
  Cases_on `h.inst_opcode = PHI` >| [ALL_TAC,
    simp[phis_prov_def, phis_taint_def] >> gen_tac >>
    Cases_on `v IN fresh` >> simp[]] >>
  `!op. MEM op h.inst_operands ==> op_prov H op = op_prov G op /\
       op_taint tg op SUBSET op_taint tn op` by
    (Cases >> simp[op_prov_def, op_taint_def] >> strip_tac >>
     `s NOTIN fresh` by metis_tac[MEM] >> simp[] >> fs[op_taint_def]) >>
  `phi_prov prev H h = phi_prov prev G h /\
   phi_taint prev tg h SUBSET phi_taint prev tn h` by
    (Cases_on `prev` >> simp[phi_prov_def, phi_taint_def] >>
     CASE_TAC >> simp[] >> metis_tac[execEquivParamBaseTheory.resolve_phi_MEM]) >>
  qpat_x_assum `(_ /\ _ /\ _) ==> (!v. FLOOKUP (phis_prov prev H xs) v = _) /\ _` mp_tac >> impl_tac >- metis_tac[MEM] >> strip_tac >>
  simp[phis_prov_def, phis_taint_def] >>
  Cases_on `h.inst_outputs` >> fs[set_prov_def, set_var_taint_def, op_taint_def, DRESTRICT_UNIV] >>
  rename1 `h.inst_outputs = out::rest` >>
  Cases_on `rest` >> simp[set_prov_def, set_var_taint_def, op_taint_def,
                           FLOOKUP_DRESTRICT, FLOOKUP_UPDATE, DRESTRICT_UNIV] >>
  rpt strip_tac >>
  Cases_on `phi_prov prev G h` >> Cases_on `v = out` >> Cases_on `v IN fresh` >>
  gvs[FLOOKUP_DRESTRICT, FLOOKUP_UPDATE] >>
  rpt CASE_TAC >> gvs[] >>
  qpat_x_assum `!w. (case FLOOKUP (phis_taint prev tg xs) w of _ => _ | _ => _) SUBSET _`
    (assume_tac o Q.SPEC `v`) >> gvs[] >> metis_tac[]
QED

Triviality m2v_pvars_set_edge:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  fn_cfg_edge fn bb.bb_label succ.bb_label /\
  get_instruction bb k = SOME i /\ is_terminator i.inst_opcode /\
  m2v_pvars_set fn bb k t /\
  (!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
      lookup_var pvar t1 = lookup_var pvar t) ==>
  m2v_pvars_set fn succ (phi_prefix_length succ.bb_instructions) t1
Proof
  strip_tac >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `k = LENGTH bb.bb_instructions - 1` by fs[bb_well_formed_def, get_instruction_def] >>
  simp[m2v_pvars_set_def] >> rpt gen_tac >> strip_tac >>
  qpat_assum `!ao pvar sz. _ ==> lookup_var pvar t1 = _`
    (qspecl_then [`ao`, `pvar`, `32`] mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  conj_tac
  >- (disch_tac >>
      qpat_x_assum `m2v_pvars_set fn bb _ t`
        (mp_tac o Q.SPECL [`ao`, `pvar`, `32`] o REWRITE_RULE [m2v_pvars_set_def]) >>
      simp[] >> strip_tac >>
      Cases_on `?q. q < LENGTH bb.bb_instructions - 1 /\
         (EL q bb.bb_instructions).inst_opcode = MSTORE /\
         MEM (Var ao) (EL q bb.bb_instructions).inst_operands`
      >- (qpat_x_assum `?q:num. _ /\ _ /\ _` strip_assume_tac >>
          qpat_assum `!j:num. _ ==> IS_SOME (lookup_var pvar t)`
            (qspec_then `q` mp_tac) >> simp[] >> decide_tac) >>
      qpat_x_assum `(!path. is_fn_path fn path /\ _ ==> _) ==> IS_SOME (lookup_var pvar t)` mp_tac >>
      impl_tac >- (rpt strip_tac >>
      `is_fn_path fn (path ++ [succ.bb_label])` by metis_tac[is_fn_path_snoc] >>
      qpat_x_assum `!path. is_fn_path fn path /\ path <> [] /\ _ /\ LAST path = succ.bb_label ==> _`
        (qspec_then `path ++ [succ.bb_label]` mp_tac) >>
      simp[LAST_APPEND, HD_APPEND_NOT_NIL] >> strip_tac >>
      rename1 `w_bb.bb_label = EL k' (path ++ [succ.bb_label])` >>
      fs[EL_APPEND_EQN] >>
      Cases_on `k' < LENGTH path - 1`
      >- (qexistsl_tac [`k'`, `w_bb`, `w_inst`] >> simp[]) >>
      `k' = LENGTH path - 1` by decide_tac >>
      `EL k' path = LAST path` by metis_tac[LAST_EL, arithmeticTheory.PRE_SUB1] >>
      `w_bb = bb` by metis_tac[same_label_same_block] >>
      `?q. q < LENGTH bb.bb_instructions /\ EL q bb.bb_instructions = w_inst` by
        metis_tac[MEM_EL] >>
      `q < LENGTH bb.bb_instructions - 1` by
        (Cases_on `q < LENGTH bb.bb_instructions - 1` >> simp[] >>
         `q = LENGTH bb.bb_instructions - 1` by decide_tac >>
         gvs[get_instruction_def, is_terminator_def]) >>
      metis_tac[]) >> simp[]) >>
  rpt strip_tac >>
  `MEM (EL j succ.bb_instructions)
      (TAKE (phi_prefix_length succ.bb_instructions) succ.bb_instructions)` by
    (simp[MEM_EL] >> qexists_tac `j` >>
     simp[EL_TAKE, LENGTH_TAKE_EQ, arithmeticTheory.MIN_DEF]) >>
  drule_then strip_assume_tac lowerDloadPtrPhiTheory.phi_prefix_member >> gvs[]
QED

(* Row 3: a terminator entering a block. *)
Theorem m2v_pull_terminator:
  ^(m2v_pull_row 2)
Proof
  PURE_REWRITE_TAC [pullback_at_def] >> strip_tac >>
  map_every Q.X_GEN_TAC [`stk'`, `PG'`, `G'`, `tg`, `target`, `j`, `j1`,
                         `t`, `te`, `t1`, `fuel`] >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (fn th => let val rel = BETA_RULE th in
        assume_tac rel >> map_every assume_tac (List.take (CONJUNCTS rel, 5)) end)))
    STRIP_ASSUME_TAC) >>
  rename1 `frame_reachable_while F _ vs C stk PG G tn fn i s` >>
  `MEM j.inst_opcode [JMP; JNZ; DJMP]` by
    (drule_all_then strip_assume_tac step_inst_ok_terminator_jump >> simp[]) >>
  `~MEM j.inst_opcode [ASSIGN; REVERT; MSTORE; RETURN]` by fs[] >>
  mp_tac (Q.INST [`fn':ir_function` |-> `target:ir_function`] m2v_pull_control_pair) >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg target j t``)` kall_tac >>
  strip_tac >> qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    metis_tac[m2v_row8_source_facts] >>
  `active_inst fn i s` by
    (`EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
     metis_tac[frameRawProjectionTheory.frame_reachable_raw, contextRawReachableTheory.raw_reachable_active]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all_then mp_tac decode_stop_head_opcode >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `i.inst_opcode <> INVOKE` by fs[] >>
  `step_inst_base i t = OK te` by fs[step_inst_non_invoke] >>
  drule_all_then strip_assume_tac m2v_jump_reflect >>
  qpat_x_assum `te = jump_to lbl t` SUBST_ALL_TAC >>
  qabbrev_tac `se = jump_to lbl s` >>
  qabbrev_tac `te = jump_to lbl t` >>
  `se.vs_current_bb = te.vs_current_bb` by simp[Abbr `se`, Abbr `te`, jump_to_def] >>
  qpat_x_assum `target = FST _` SUBST_ALL_TAC >>
  drule_all_then strip_assume_tac (Q.INST [`s` |-> `se:venom_state`, `t` |-> `te:venom_state`] m2v_supply_block_phis) >>
  rename1 `lookup_block se.vs_current_bb fn.fn_blocks = SOME succ` >>
  rename1 `eval_phis te xs = OK tp` >>
  `!u. MEM u xs ==> MEM u (fn_insts fn) /\ u.inst_opcode = PHI` by
    (rpt strip_tac >> `MEM u succ.bb_instructions /\ u.inst_opcode = PHI` by
       metis_tac[lowerDloadPtrPhiTheory.phi_prefix_member] >>
     simp[fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
     qexists_tac `succ` >> simp[] >> metis_tac[lookup_block_MEM]) >>
  `!u v. MEM u xs ==> (MEM (Var v) u.inst_operands \/ MEM v u.inst_outputs) ==>
    v NOTIN m2v_fresh_vars fn` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn s stk``)) tn se
     (te with vs_vars := DRESTRICT te.vs_vars (COMPL (m2v_fresh_vars fn)))` by
    (simp[Abbr `se`, Abbr `te`, jump_to_def] >>
     qpat_assum `taint_agree _ _ _ tn s _`
       (mp_tac o Q.SPEC `lbl` o GEN ``lbl:string`` o MATCH_MP taint_agree_jump_to) >> simp[jump_to_def]) >>
  drule_all_then strip_assume_tac (Q.INST [`s` |-> `se:venom_state`, `t` |-> `te:venom_state`] m2v_phi_agree) >>
  qpat_x_assum `t1 = _` SUBST_ALL_TAC >>
  qabbrev_tac `k = phi_prefix_length succ.bb_instructions` >>
  rename1 `eval_phis se xs = OK sp` >>
  qabbrev_tac `s1 = sp with vs_inst_idx := k` >>
  `sp = se with vs_vars := sp.vs_vars /\ tp = te with vs_vars := tp.vs_vars` by
    metis_tac[eval_phis_only_updates_vs_vars] >>
  `sp.vs_current_bb = se.vs_current_bb /\ sp.vs_allocas = s.vs_allocas /\
    sp.vs_memory = s.vs_memory /\ sp.vs_initial_fmp = s.vs_initial_fmp /\
    sp.vs_alloca_next = s.vs_alloca_next /\ tp.vs_current_bb = te.vs_current_bb` by
    (qpat_assum `sp = _ with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `tp = _ with vs_vars := _` (fn th => once_rewrite_tac[th]) >>
     simp[Abbr `se`, jump_to_def]) >>
  `enters_block fn se s1` by
    (simp[enters_block_def, Abbr `s1`, Abbr `k`] >>
     metis_tac[lowerDloadPtrPhiTheory.phi_prefix_computations]) >>
  qabbrev_tac `i1 = EL k succ.bb_instructions` >>
  `active_inst fn i1 s1` by
    (`bb_well_formed succ` by metis_tac[wf_function_bb_well_formed, lookup_block_MEM] >>
     simp[active_inst_def, Abbr `s1`, Abbr `i1`, Abbr `k`] >> qexists_tac `succ` >>
     qpat_assum `lookup_block se.vs_current_bb fn.fn_blocks = SOME succ`
       (fn th => simp[MATCH_MP lookup_block_MEM th, MATCH_MP lookup_block_label th, phi_prefix_length_lt_wf])) >>
  `~se.vs_halted` by
    (qpat_assum `taint_agree _ D _ _ se _`
       (mp_tac o AP_TERM ``venom_state_vs_halted`` o MATCH_MP taint_agree_frame) >> simp[]) >>
  `frame_reachable_while F (\G tn fn u s. ~decode_stop G tn fn s) vs C stk PG (entry_prov fn se G)
      (entry_taint_vars fn se tn) fn i1 s1` by
    (irule frame_reachable_while_block >> simp[] >>
     qexistsl_tac [`fuel`, `i`, `s`] >> simp[step_inst_non_invoke]) >>
  `s1.vs_current_bb = tp.vs_current_bb /\ s1.vs_inst_idx = k /\
    te.vs_prev_bb = se.vs_prev_bb` by
    (qpat_assum `taint_agree _ D _ _ se _`
       (mp_tac o AP_TERM ``venom_state_vs_prev_bb`` o MATCH_MP taint_agree_frame) >>
     simp[Abbr `s1`]) >>
  mp_tac (Q.INST [`i` |-> `i1:instruction`, `j` |-> `j1:instruction`,
    `s` |-> `s1:venom_state`, `t` |-> `tp with vs_inst_idx := k`] m2v_active_supply_cursor) >>
  impl_tac >- simp[Abbr `k`] >> strip_tac >>
  mp_tac (Q.INST [`fresh` |-> `m2v_fresh_vars fn`, `H` |-> `G':(string, num # num) fmap`,
    `prev` |-> `se.vs_prev_bb`] m2v_phis_ghosts) >>
  disch_then (qspec_then `xs` mp_tac) >> impl_tac >- asm_rewrite_tac[] >>
  strip_tac >>
  `!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list fn) ==>
     lookup_var ao s1 = lookup_var ao s /\ lookup_var pvar tp = lookup_var pvar t` by
    (rpt strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
     `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
     rename1 `ai.inst_outputs = [ao]` >>
     `!u. MEM u xs ==> u.inst_opcode = PHI ==> ~MEM ao u.inst_outputs` by
       (rpt strip_tac >> `u = ai` by metis_tac[ssa_alloca_output_unique, MEM] >> fs[]) >>
     `!u. MEM u xs ==> u.inst_opcode = PHI ==> ~MEM pvar u.inst_outputs` by metis_tac[] >>
     mp_tac (Q.SPECL [`se`, `xs`, `ao`, `sp`] eval_phis_flookup_not_phi_output) >>
     mp_tac (Q.SPECL [`te`, `xs`, `pvar`, `tp`] eval_phis_flookup_not_phi_output) >>
     simp[] >> simp[Abbr `s1`, lookup_var_def, Abbr `se`, Abbr `te`, jump_to_def]) >>
  `fn_cfg_edge fn bb.bb_label succ.bb_label` by
    (drule_all_then strip_assume_tac simplifyCfgMergeRunsTheory.scfg_active_terminator_last >>
     `MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\ succ.bb_label = se.vs_current_bb` by
       metis_tac[lookup_block_MEM, lookup_block_label] >>
     `MEM se.vs_current_bb (get_successors i)` by
       metis_tac[venomExecProofsTheory.step_inst_base_term_succs] >>
     simp[fn_cfg_edge_def] >> qexists_tac `bb` >> simp[] >>
     rename1 `i = LAST other.bb_instructions` >>
     `other = bb` by metis_tac[same_label_same_block] >>
     qpat_x_assum `other = bb` SUBST_ALL_TAC >>
     asm_simp_tac (srw_ss()) [cfgNormBaseTheory.bb_succs_nonempty, MEM_nub, MEM_REVERSE] >>
     qpat_assum `i = LAST bb.bb_instructions` (fn th => once_rewrite_tac[GSYM th]) >>
     qpat_assum `se.vs_current_bb = te.vs_current_bb` (fn th =>
       qpat_assum `MEM se.vs_current_bb (get_successors i)` (ACCEPT_TAC o REWRITE_RULE [th]))) >>
  `m2v_pvars_set fn succ k (tp with vs_inst_idx := k)` by
    (mp_tac (Q.INST [`bb` |-> `bb:basic_block`, `t` |-> `t:venom_state`,
       `t1` |-> `tp with vs_inst_idx := k`, `k` |-> `s.vs_inst_idx`] m2v_pvars_set_edge) >>
     simp[Abbr `k`] >> disch_then match_mp_tac >>
     conj_tac >- (qpat_assum `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb`
       (ACCEPT_TAC o MATCH_MP lookup_block_MEM)) >>
     qpat_assum `!ao pvar sz. _ ==> lookup_var ao s1 = _ /\ _`
       (mp_tac o REWRITE_RULE [lookup_var_def]) >> simp[NoAsms, lookup_var_def] >> metis_tac[]) >>
  qpat_assum `taint_agree _ D _ (_ with t_var := _) sp _`
    (mp_tac o Q.INST [`n` |-> `k:num`] o MATCH_MP taint_agree_inst_idx) >>
  disch_then assume_tac >>
  qunabbrev_tac `k` >>
  qexistsl_tac [`stk`, `PG`, `entry_prov fn se G`, `entry_taint_vars fn se tn`, `fn`, `i1`, `s1`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `(^(bnorm ``^m2v_promoted_bytes fn s1 stk``)) = ^(bnorm ``^m2v_promoted_bytes fn s stk``)` by
    simp[EXTENSION, in_promoted_region_def, Abbr `s1`] >>
  `!v m. FLOOKUP (entry_taint_vars (^(bnorm ``^m2v_Tf fn``)) te tg).t_var v = SOME m ==>
     m SUBSET {k | k < 32}` by
    (drule_then (qspecl_then [`te`, `^(bnorm ``^m2v_Tf fn``)`] ACCEPT_TAC)
       lowerDloadPtrTaintBoundsTheory.dload_entry_taint_bound) >>
  BETA_TAC >> simp[NoAsms] >> (conj_tac >- first_assum ACCEPT_TAC) >>
  qpat_assum `lookup_block se.vs_current_bb fn.fn_blocks = SOME succ` (fn ls =>
    qpat_assum `lookup_block te.vs_current_bb _ = SOME bb''` (fn lt =>
      qpat_x_assum `xs = TAKE _ succ.bb_instructions` (fn es =>
        qpat_x_assum `xs = TAKE _ bb''.bb_instructions` (fn et =>
          let val entry = SIMP_RULE (srw_ss()) [entry_prov_def, entry_taint_vars_def, ls, lt]
              val prefix = ONCE_REWRITE_RULE [ptrPhiUpdateTheory.phis_prov_prefix, ptrPhiUpdateTheory.phis_taint_prefix]
              val same = REWRITE_RULE [GSYM es, GSYM et]
          in
            simp[NoAsms, entry_prov_def, entry_taint_vars_def, ls, lt] >>
            ONCE_REWRITE_TAC [ptrPhiUpdateTheory.phis_prov_prefix, ptrPhiUpdateTheory.phis_taint_prefix] >>
            rewrite_tac [GSYM es, GSYM et] >>
            qpat_assum `frame_reachable_while F _ vs C stk PG (entry_prov fn se G) _ fn i1 s1`
              (assume_tac o same o prefix o entry) >>
            qpat_assum `!v m. FLOOKUP (entry_taint_vars _ te tg).t_var v = SOME m ==> _`
              (assume_tac o same o prefix o entry)
          end)))) >>
  `!off. mload off s1 = mload off s` by simp[mload_def, Abbr `s1`] >>
  qpat_assum `te.vs_prev_bb = se.vs_prev_bb` (fn th => rewrite_tac[th]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  (conj_tac >- (conj_tac >- (qpat_assum `!v m. FLOOKUP (phis_taint te.vs_prev_bb tg xs) v = _ ==> _`
                 (fn th => qpat_assum `te.vs_prev_bb = se.vs_prev_bb`
                    (fn eq => ACCEPT_TAC (REWRITE_RULE [eq] th)))) >> first_assum ACCEPT_TAC)) >>
  `~(?bb a z. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
       revert_forward_pair bb a z /\ a < s1.vs_inst_idx /\ s1.vs_inst_idx <= z)` by
    (rpt strip_tac >>
     drule_all_then assume_tac concretizePtrCoverageStaticMemTheory.enters_block_before_revert_window >>
     decide_tac) >>
  disj1_tac >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  reverse conj_tac
  >- (qpat_assum `~(?bb a z. lookup_block s1.vs_current_bb fn.fn_blocks = SOME bb /\
          revert_forward_pair bb a z /\ a < s1.vs_inst_idx /\ s1.vs_inst_idx <= z)` mp_tac >> simp[]) >>
  rpt conj_tac >>
  qpat_assum `!off. mload off s1 = mload off s` (fn th => rewrite_tac[th]) >>
  qpat_assum `(^(bnorm ``^m2v_promoted_bytes fn s1 stk``)) = _`
    (fn th => PURE_REWRITE_TAC[th]) >>
  FIRST [first_assum ACCEPT_TAC, ALL_TAC] >| [
    qpat_assum `LIST_REL _ stk stk'` mp_tac >>
    simp[NoAsms, arithmeticTheory.ADD_COMM],
    qpat_assum `taint_agree _ D _ _ (sp with vs_inst_idx := _) _` mp_tac >>
    simp[NoAsms, Abbr `s1`, venom_state_fupdcanon],
    qpat_assum `lookup_block se.vs_current_bb fn.fn_blocks = SOME succ` mp_tac >>
    qpat_assum `sp.vs_current_bb = se.vs_current_bb` (fn eq =>
      simp[NoAsms, Abbr `s1`, eq]) >> disch_tac >> first_assum ACCEPT_TAC,
    qpat_assum `allocas_non_overlapping s` mp_tac >>
    qpat_assum `sp.vs_allocas = s.vs_allocas` (fn eq =>
      simp[NoAsms, eq, allocas_non_overlapping_def, Abbr `s1`]),
    rpt strip_tac >> qpat_assum `!ao pvar sz. _ ==> lookup_var ao s1 = _ /\ _`
      (qspecl_then [`ao`, `pvar`, `sz`] mp_tac) >> simp[] >>
    fs[Abbr `s1`] >> metis_tac[],
    rpt gen_tac >> strip_tac >>
    qpat_assum `!ao pvar sz. _ ==> lookup_var ao s1 = _ /\ _`
      (qspecl_then [`ao`, `pvar`, `32`] mp_tac) >> simp[] >> strip_tac >>
    fs[lookup_var_def] >> metis_tac[arithmeticTheory.ADD_COMM],
    qpat_assum `!b. b IN tg.t_mem /\ _ ==> _` mp_tac >>
    qpat_assum `sp.vs_allocas = s.vs_allocas` (fn ea =>
      qpat_assum `sp.vs_alloca_next = s.vs_alloca_next` (fn en =>
        qpat_assum `sp.vs_initial_fmp = s.vs_initial_fmp` (fn ef =>
          simp[NoAsms, Abbr `s1`, in_promoted_region_def, ea,en,ef]))),
    rpt strip_tac >> qpat_assum `!v. op_taint _ (Var v) SUBSET if _ then _ else _`
      (qspec_then `v` mp_tac) >>
    qpat_assum `v NOTIN m2v_fresh_vars fn` (fn th => simp[NoAsms, th]),
    rpt strip_tac >>
    drule_then assume_tac m2v_promo_list_in_fresh_vars >>
    qpat_assum `!v. op_taint _ (Var v) SUBSET if _ then _ else _`
      (qspec_then `pvar` mp_tac) >> simp[] >>
    qpat_assum `!ao pvar sz. _ ==> lookup_var ao s1 = _ /\ _`
      (qspecl_then [`ao`, `pvar`, `32`] mp_tac) >>
    simp[] >> metis_tac[SUBSET_TRANS]
  ]
QED

(* Before the n-th reading. *)
Theorem m2v_pull_terminator_upto:
  ^(m2v_pull_cut_row 2)
Proof
  cheat
QED

(* Row 4: INVOKE entry.  The pushed frames relate by the saved-frame clause
   of m2v_pair: target variable taint below the source's off the fresh
   variables, fresh entries below the promoted words' memory taint. *)
Triviality m2v_setup_entry:
  (setup_callee callee args u = SOME v ==>
    fn_entry_label callee = SOME v.vs_current_bb /\ v.vs_inst_idx = 0 /\
    v.vs_vars = FEMPTY /\ v.vs_allocas = FEMPTY /\ v.vs_memory = u.vs_memory /\
    v.vs_initial_fmp = u.vs_initial_fmp /\ v.vs_alloca_next = u.vs_alloca_next) /\
  (IS_SOME (fn_entry_label callee) ==> ?v. setup_callee callee args u = SOME v)
Proof
  Cases_on `callee.fn_blocks` >> simp[setup_callee_def, fn_entry_label_def, entry_block_def] >>
  disch_then (SUBST1_TAC o SYM) >> simp[]
QED

Triviality m2v_enters_no_phi:
  lookup_block u.vs_current_bb callee.fn_blocks = SOME b /\
  EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions /\ u.vs_inst_idx = 0 ==>
  (enters_block callee u v <=> v = u)
Proof
  strip_tac >>
  `u with vs_inst_idx := 0 = u` by simp[venom_state_component_equality] >>
  simp[enters_block_def, eval_phis_no_phis, no_phis_phi_prefix_length_zero]
QED

Triviality m2v_entry_label_heads:
  fn_entry_label callee = SOME lbl /\ fn_entry_label target = SOME lbl ==>
  target.fn_blocks <> [] /\
  (HD target.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label
Proof
  Cases_on `callee.fn_blocks` >> Cases_on `target.fn_blocks` >>
  simp[fn_entry_label_def, entry_block_def]
QED

Triviality m2v_setup_ignores_vars:
  setup_callee callee args (s with vs_vars := vars) = setup_callee callee args s
Proof
  simp[setup_callee_def, venom_state_component_equality]
QED

Theorem m2v_pull_invoke:
  ^(m2v_pull_row 3)
Proof
  PURE_REWRITE_TAC [pullback_at_def] >> strip_tac >>
  map_every Q.X_GEN_TAC [`stk'`, `PG'`, `G'`, `tg`, `caller`, `target_call`, `t`,
                         `nm`, `ops`, `callee'`, `args`, `ct`, `t1`, `j`] >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (fn th => let val rel = BETA_RULE th in
        assume_tac rel >> map_every assume_tac (List.take (CONJUNCTS rel, 5)) end)))
    STRIP_ASSUME_TAC) >>
  rename1 `frame_reachable_while F _ vs C stk PG G tn fn i s` >>
  mp_tac (Q.INST [`j:instruction` |-> `target_call:instruction`, `fn':ir_function` |-> `caller:ir_function`]
    m2v_pull_control_pair) >>
  impl_tac >- (rpt conj_tac >> simp[] >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg caller target_call t``)` kall_tac >>
  strip_tac >> qpat_x_assum `target_call = i` SUBST_ALL_TAC >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `active_inst fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, contextRawReachableTheory.raw_reachable_active] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all_then mp_tac decode_stop_head_opcode >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `!oper. MEM oper ops ==> MEM oper i.inst_operands` by
    (qpat_assum `decode_invoke i = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [decode_invoke_def, AllCaseEqs()]) >>
     simp[]) >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `eval_operands ops s = SOME args` by
    (`eval_operands ops s = eval_operands ops t` suffices_by simp[] >>
     irule o1ContractCfgNormTheory.supply_eval_operands_cong >> rpt strip_tac >>
     rename1 `MEM oper ops` >>
     `MEM oper i.inst_operands` by metis_tac[] >>
     `eval_operand oper s = eval_operand oper tr` by
       metis_tac[taint_ok_invoke_operand, taint_agree_operand_clean] >>
     `!v. oper = Var v ==> v NOTIN m2v_fresh_vars fn` by metis_tac[] >>
     fs[Abbr `tr`, m2v_eval_restricted]) >>
  `lookup_function nm C'.ctx_functions =
    OPTION_MAP (^(bnorm ``^m2v_Tf``)) (lookup_function nm C.ctx_functions)` by
    (qpat_assum `C' = _` SUBST1_TAC >> simp[] >>
     qspecl_then [`nm`, `C.ctx_functions`, `^(bnorm ``^m2v_Tf``)`]
       mp_tac lookup_function_map >> simp[m2v_supply_first_label]) >>
  Cases_on `lookup_function nm C.ctx_functions` >> fs[] >>
  rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
  `callee' = ^(bnorm ``^m2v_Tf callee``)` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `FST _ = callee'` kall_tac >>
  qpat_assum `setup_callee callee' args t = SOME ct`
    (strip_assume_tac o MATCH_MP (CONJUNCT1 m2v_setup_entry)) >>
  `fn_entry_label callee = SOME ct.vs_current_bb` by
    (qpat_assum `callee' = FST _` (fn eq =>
       qpat_assum `fn_entry_label callee' = SOME _`
         (ACCEPT_TAC o REWRITE_RULE [eq, m2v_supply_first_label]))) >>
  qabbrev_tac `lbl = ct.vs_current_bb` >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee /\ first_block_no_phi callee` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`] m2v_supply_entry_blocks) >>
  impl_tac >- simp[] >> strip_tac >>
  `?cs. setup_callee callee args s = SOME cs` by
    (irule (CONJUNCT2 m2v_setup_entry) >> simp[]) >>
  pop_assum strip_assume_tac >>
  qpat_assum `setup_callee callee args s = SOME cs`
    (strip_assume_tac o MATCH_MP (CONJUNCT1 m2v_setup_entry)) >>
  `cs.vs_current_bb = lbl /\ ct.vs_current_bb = lbl` by
    (simp[Abbr `lbl`] >> metis_tac[optionTheory.SOME_11]) >>
  `t1 = ct /\ enters_block callee cs cs` by
    (`?b. lookup_block cs.vs_current_bb callee.fn_blocks = SOME b /\
       EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by simp[] >>
     `?b. lookup_block ct.vs_current_bb callee'.fn_blocks = SOME b /\
       EVERY (\i. i.inst_opcode <> PHI) b.bb_instructions` by simp[] >>
     metis_tac[m2v_enters_no_phi]) >>
  `?inst. active_inst callee inst cs` by
    (rename1 `lookup_block lbl callee.fn_blocks = SOME b` >>
     `MEM b callee.fn_blocks` by metis_tac[lookup_block_MEM] >>
     `bb_well_formed b` by metis_tac[wf_function_def] >>
     qexists_tac `HD b.bb_instructions` >> simp[active_inst_def] >>
     qexists_tac `b` >>
     qpat_assum `bb_well_formed b`
       (assume_tac o CONJUNCT1 o REWRITE_RULE [bb_well_formed_def]) >>
     simp[LENGTH_NON_NIL, EL]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `frame = <|cf_fn := fn; cf_inst := i; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  `frame_reachable_while F (\G tn fn u s. ~decode_stop G tn fn s)
    vs C (frame::stk) (MAP (op_prov G) ops) FEMPTY
      (tn with t_var := FEMPTY) callee inst cs` by
    (simp[Abbr `frame`] >>
     irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
     simp[] >> metis_tac[]) >>
  `!oper. MEM oper ops ==> op_prov G' oper = op_prov G oper` by
    (gen_tac >> strip_tac >> `MEM oper i.inst_operands` by metis_tac[] >>
     Cases_on `oper` >> fs[op_prov_def]) >>
  `MAP (op_prov G') ops = MAP (op_prov G) ops` by simp[MAP_CONG] >>
  `callee'.fn_blocks <> [] /\
    (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (irule m2v_entry_label_heads >> qexists_tac `lbl` >> simp[m2v_supply_first_label]) >>
  qunabbrev_tac `tr` >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn'` |-> `callee':ir_function`] taint_agree_setup_callee) >>
  qpat_x_assum `setup_callee callee' args (_ with vs_vars := _) = _`
    (assume_tac o ONCE_REWRITE_RULE [m2v_setup_ignores_vars]) >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn s stk``))
    (tn with t_var := FEMPTY) cs ct` by metis_tac[optionTheory.SOME_11] >>
  `^(bnorm ``^m2v_promoted_bytes callee cs (frame::stk)``) =
    ^(bnorm ``^m2v_promoted_bytes fn s stk``)` by
    simp[Abbr `frame`, EXTENSION, in_promoted_region_def] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`, `i` |-> `inst:instruction`,
    `s` |-> `cs:venom_state`, `t` |-> `ct:venom_state`] m2v_active_supply_cursor) >>
  impl_tac >- gvs[] >> strip_tac >>
  qexistsl_tac [`frame::stk`, `FEMPTY`,
                `tn with t_var := FEMPTY`, `callee`, `inst`, `cs`] >>
  simp[op_taint_def, DRESTRICT_FEMPTY] >>
  conj_tac
  >- (gen_tac >> strip_tac
      >- (simp[] >> first_assum ACCEPT_TAC) >>
      qpat_assum `!cf. MEM cf stk' ==> _` (qspec_then `cf` mp_tac) >> simp[]) >>
  disj1_tac >>
  simp[Abbr `frame`, allocas_non_overlapping_empty, m2v_entry_promoted_unbound,
       lookup_var_def, op_taint_def] >>
  rpt conj_tac
  >- (qexistsl_tac [`tn`, `tg`] >> simp[] >>
      conj_tac >-
        qpat_assum `!v. v NOTIN m2v_fresh_vars fn ==> _`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_taint_def]) >>
      qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [lookup_var_def, op_taint_def]))
  >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar t) ==> _` mp_tac >>
      simp[lookup_var_def, mload_def])
  >- (qpat_x_assum `LIST_REL _ stk stk'` mp_tac >>
      simp[lookup_var_def, mload_def, op_taint_def]) >>
  `ct with vs_vars := FEMPTY = ct` by simp[venom_state_component_equality] >>
  simp[] >>
  gen_tac >> disch_tac >>
  qpat_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >>
  impl_tac >- first_assum ACCEPT_TAC >>
  strip_tac >> simp[]
QED

(* Before the n-th reading. *)
Theorem m2v_pull_invoke_upto:
  ^(m2v_pull_cut_row 3)
Proof
  cheat
QED

(* The callee starts with the caller's promoted byte mask and empty
   variable maps. Both pushed frames use the same original INVOKE. *)
Triviality m2v_prefix_call_entry:
  ^(bnorm ``^m2v_hyps /\ ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME callee /\ eval_operands ops s = SOME args /\
    setup_callee callee args s = SOME cs ==>
    lookup_function nm C'.ctx_functions = SOME (^m2v_Tf callee) /\
    eval_operands ops t = SOME args /\
    ?ct first.
      setup_callee (^m2v_Tf callee) args t = SOME ct /\
      enters_block callee cs cs /\ enters_block (^m2v_Tf callee) ct ct /\
      active_inst callee first cs /\
      ^m2v_pair vs C D
        (<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
           cf_prov := G; cf_tvar := tn.t_var|> :: stk)
        (<|cf_fn := ^m2v_Tf fn; cf_inst := i; cf_state := t; cf_params := PG;
           cf_prov := DRESTRICT G (COMPL (m2v_fresh_vars fn)); cf_tvar := tg.t_var|> :: stk')
        (MAP (op_prov G) ops) FEMPTY (tn with t_var := FEMPTY)
        (tg with t_var := FEMPTY) callee first cs ct``)
Proof
  strip_tac >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `active_inst fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, contextRawReachableTheory.raw_reachable_active] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee /\ first_block_no_phi callee` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all_then mp_tac decode_stop_head_opcode >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `!oper. MEM oper ops ==> MEM oper i.inst_operands` by
    (qpat_assum `decode_invoke i = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [decode_invoke_def, AllCaseEqs()]) >>
     simp[]) >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `eval_operands ops t = SOME args` by
    (`eval_operands ops s = eval_operands ops t` suffices_by simp[] >>
     irule o1ContractCfgNormTheory.supply_eval_operands_cong >> rpt strip_tac >>
     rename1 `MEM oper ops` >> `MEM oper i.inst_operands` by metis_tac[] >>
     `eval_operand oper s = eval_operand oper tr` by
       metis_tac[taint_ok_invoke_operand, taint_agree_operand_clean] >>
     `!v. oper = Var v ==> v NOTIN m2v_fresh_vars fn` by metis_tac[] >>
     fs[Abbr `tr`, m2v_eval_restricted]) >>
  qabbrev_tac `callee' = ^(bnorm ``^m2v_Tf callee``)` >>
  `lookup_function nm C'.ctx_functions = SOME callee'` by
    (qpat_assum `C' = _` SUBST1_TAC >>
     qspecl_then [`nm`, `C.ctx_functions`, `^(bnorm ``^m2v_Tf``)`]
       mp_tac lookup_function_map >> simp[Abbr `callee'`, m2v_supply_first_label]) >>
  drule_then strip_assume_tac (CONJUNCT1 m2v_setup_entry) >>
  `callee'.fn_blocks <> [] /\
    (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (irule m2v_entry_label_heads >> qexists_tac `cs.vs_current_bb` >>
     simp[Abbr `callee'`, m2v_supply_first_label]) >>
  `?ct. setup_callee callee' args tr = SOME ct` by
    (irule (CONJUNCT2 m2v_setup_entry) >>
     simp[Abbr `callee'`, m2v_supply_first_label]) >>
  pop_assum strip_assume_tac >>
  `setup_callee callee' args t = SOME ct` by fs[Abbr `tr`, m2v_setup_ignores_vars] >>
  qpat_assum `setup_callee callee' args tr = SOME ct`
    (strip_assume_tac o MATCH_MP (CONJUNCT1 m2v_setup_entry)) >>
  `ct.vs_current_bb = cs.vs_current_bb` by
    fs[Abbr `callee'`, m2v_supply_first_label] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`, `lbl` |-> `cs.vs_current_bb`] m2v_supply_entry_blocks) >>
  impl_tac >- simp[] >> strip_tac >>
  `enters_block callee cs cs /\ enters_block callee' ct ct` by
    (simp[Abbr `callee'`] >> metis_tac[m2v_enters_no_phi]) >>
  `?first. active_inst callee first cs` by
    (rename1 `lookup_block cs.vs_current_bb callee.fn_blocks = SOME b` >>
     `MEM b callee.fn_blocks` by metis_tac[lookup_block_MEM] >>
     qexists_tac `HD b.bb_instructions` >> simp[active_inst_def] >>
     qexists_tac `b` >> fs[wf_function_def, bb_well_formed_def, LENGTH_NON_NIL, EL] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `frame = <|cf_fn := fn; cf_inst := i; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  `frame_reachable_while F ^m2v_Q vs C (frame::stk) (MAP (op_prov G) ops) FEMPTY
      (tn with t_var := FEMPTY) callee first cs` by
    (simp[Abbr `frame`] >>
     irule (SRULE [callee_entry_taint_false] (Q.SPEC `F` frame_reachable_while_call)) >>
     simp[] >> metis_tac[]) >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn'` |-> `callee':ir_function`] taint_agree_setup_callee) >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn s stk``))
    (tn with t_var := FEMPTY) cs ct` by metis_tac[optionTheory.SOME_11] >>
  `ct with vs_vars := FEMPTY = ct` by simp[venom_state_component_equality] >>
  `^(bnorm ``^m2v_promoted_bytes callee cs (frame::stk)``) =
   ^(bnorm ``^m2v_promoted_bytes fn s stk``)` by
    simp[Abbr `frame`, EXTENSION, in_promoted_region_def] >>
  conj_tac >- fs[Abbr `callee'`] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ct`, `first`] >>
  simp[Abbr `callee'`, Abbr `frame`, FLOOKUP_DRESTRICT, DRESTRICT_FEMPTY,
       allocas_non_overlapping_empty, m2v_entry_promoted_unbound, lookup_var_def, op_taint_def] >>
  rpt conj_tac
  >- (gen_tac >> Cases_on `v IN m2v_fresh_vars fn` >> simp[FLOOKUP_DRESTRICT])
  >- (qexistsl_tac [`tn`, `tg`] >> simp[] >>
      conj_tac >-
        qpat_assum `!v. v NOTIN m2v_fresh_vars fn ==> _`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_taint_def]) >>
      qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _`
        (ACCEPT_TAC o SIMP_RULE (srw_ss()) [lookup_var_def, op_taint_def]))
  >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar t) ==> _` mp_tac >>
      simp[lookup_var_def, mload_def])
  >- (qpat_x_assum `LIST_REL _ stk stk'` mp_tac >> simp[lookup_var_def, mload_def, op_taint_def]) >>
  gen_tac >> disch_tac >>
  qpat_assum `!b. b IN tg.t_mem /\ _ ==> _` (qspec_then `b` mp_tac) >>
  simp[] >> metis_tac[]
QED

(* Call entry at the source and target re-taints. *)
fun m2v_invoke_entry_at retaint = bnorm ``
  !stk stk' PG G tn tg fn i s t nm ops callee args cs.
    ^(m2v_pair_at retaint) vs C D stk stk' PG G tn tg fn i s t /\
    i.inst_opcode = INVOKE /\ decode_invoke i = SOME (nm,ops) /\
    lookup_function nm C.ctx_functions = SOME callee /\ eval_operands ops s = SOME args /\
    setup_callee callee args s = SOME cs ==>
    lookup_function nm C'.ctx_functions = SOME (^m2v_Tf callee) /\
    eval_operands ops t = SOME args /\
    ?ct first.
      setup_callee (^m2v_Tf callee) args t = SOME ct /\
      enters_block callee cs cs /\ enters_block (^m2v_Tf callee) ct ct /\
      active_inst callee first cs /\
      ^(m2v_pair_at retaint) vs C D
        (<|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
           cf_prov := G; cf_tvar := tn.t_var|> :: stk)
        (<|cf_fn := ^m2v_Tf fn; cf_inst := i; cf_state := t; cf_params := PG;
           cf_prov := DRESTRICT G (COMPL (m2v_fresh_vars fn)); cf_tvar := tg.t_var|> :: stk')
        (MAP (op_prov G) ops) FEMPTY (callee_entry_taint ^retaint G tn callee i)
        (callee_entry_taint ^retaint (DRESTRICT G (COMPL (m2v_fresh_vars fn)))
          tg (^m2v_Tf callee) i) callee first cs ct``

val m2v_prefix_call_entry_mode_statement =
  m2v_close_mode ``^(m2v_hyps_at m2v_mode) ==> ^(m2v_invoke_entry_at m2v_mode)``

Triviality m2v_intret_reflect:
  taint_agree dyn D X tn s
    (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)) /\
  taint_ok fn tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) /\
  MEM i.inst_opcode [RET; RETFMP] /\
  step_inst fuel C' i t = IntRet ret te ==>
  te = t /\ step_inst fuel C i s = IntRet ret s
Proof
  strip_tac >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh)` >>
  `eval_operands i.inst_operands s = eval_operands i.inst_operands t` by
    (`eval_operands i.inst_operands s = eval_operands i.inst_operands tr` by
       (irule taint_agree_operands_clean >>
        gvs[EVERY_MEM, taint_ok_def] >> metis_tac[]) >>
     `eval_operands i.inst_operands tr = eval_operands i.inst_operands t` by
       (irule o1ContractCfgNormTheory.supply_eval_operands_cong >>
        rpt strip_tac >> rename1 `MEM oper i.inst_operands` >>
        Cases_on `oper` >> gvs[Abbr `tr`, m2v_eval_restricted]) >>
     simp[]) >>
  `s.vs_fmp = t.vs_fmp` by
    (drule taint_agree_frame >> disch_then (mp_tac o AP_TERM ``\u:venom_state. u.vs_fmp``) >>
     simp[Abbr `tr`]) >>
  gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()]
QED

Triviality m2v_bind_outputs_restrict:
  (!v. MEM v outs ==> v NOTIN fresh) /\ bind_outputs outs vals s = SOME t ==>
  bind_outputs outs vals (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) =
  SOME (t with vs_vars := DRESTRICT t.vs_vars (COMPL fresh))
Proof
  `!bs s. (!v w. MEM (v,w) bs ==> v NOTIN fresh) ==>
    FOLDL (\u (v,w). update_var v w u)
      (s with vs_vars := DRESTRICT s.vs_vars (COMPL fresh)) bs =
    (FOLDL (\u (v,w). update_var v w u) s bs) with vs_vars :=
      DRESTRICT (FOLDL (\u (v,w). update_var v w u) s bs).vs_vars (COMPL fresh)` by
    (Induct >> simp[] >> qx_gen_tac `h` >> Cases_on `h` >> simp[] >>
     rpt strip_tac >> rename1 `FOLDL _ (update_var out value (s with vs_vars := _)) bs = _` >>
     `out NOTIN fresh` by metis_tac[] >>
     first_x_assum (qspec_then `update_var out value s` mp_tac) >>
     simp[update_var_def] >> metis_tac[]) >>
  simp[bind_outputs_def] >> rpt strip_tac >> gvs[] >>
  first_x_assum irule >> rpt strip_tac >>
  `MEM v (MAP FST (ZIP (outs, vals)))` by
    (simp[MEM_MAP] >> qexists_tac `(v,w)` >> simp[]) >>
  qpat_assum `LENGTH outs = LENGTH vals`
    (assume_tac o CONJUNCT1 o MATCH_MP MAP_ZIP) >>
  gvs[] >> metis_tac[]
QED

Triviality m2v_return_window:
  frame_reachable_while F ^m2v_Q vs C (sf::stk) PG G tn fn i s /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ src_inv_of F o2_ptr_ok D C vs ==>
  sf.cf_state.vs_alloca_next <= s.vs_alloca_next /\
  sf.cf_state.vs_initial_fmp = s.vs_initial_fmp /\
  allocas_non_overlapping sf.cf_state /\
  (!b. in_promoted_region fn s b ==>
       ~(b < sf.cf_state.vs_alloca_next \/
         ctx_has_dalloca C /\ w2n sf.cf_state.vs_initial_fmp <= b))
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `frame_cache_separated (sf::stk) s` by metis_tac[m2v_ne_cache_separated] >>
  `s.vs_initial_fmp = vs.vs_initial_fmp /\ sf.cf_state.vs_initial_fmp = vs.vs_initial_fmp` by
    (drule_then mp_tac ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >> simp[]) >>
  `alloca_inv sf.cf_state` by
    metis_tac[frame_cache_separated_def, frame_cache_separated_local] >>
  fs[frame_cache_separated_def, alloca_inv_def] >> rpt strip_tac >>
  gvs[in_promoted_region_def, allocas_from_def] >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME (pb,32)` >>
  `sf.cf_state.vs_alloca_next <= pb` by metis_tac[] >>
  `ctx_has_dalloca C ==> pb + 32 <= w2n vs.vs_initial_fmp` by
    (strip_tac >> fs[src_inv_of_def] >> metis_tac[m2v_ne_caches_below]) >>
  Cases_on `ctx_has_dalloca C` >> fs[] >> decide_tac
QED

Triviality m2v_saved_frontier_le:
  !stk s. frame_cache_separated stk s ==>
    !f. MEM f stk ==> f.cf_state.vs_alloca_next <= s.vs_alloca_next
Proof
  Induct >> simp[frame_cache_separated_def] >>
  rpt strip_tac >> gvs[] >> metis_tac[arithmeticTheory.LESS_EQ_TRANS]
QED

Triviality m2v_agree_shrink_outside_window:
  taint_agree dyn D X tn s t /\
  (!b. b IN X /\ b NOTIN Y ==>
       ~(b < s.vs_alloca_next \/ dyn /\ w2n s.vs_initial_fmp <= b)) ==>
  taint_agree dyn D Y tn s t
Proof
  simp[taint_agree_def] >> metis_tac[]
QED

(* Fixed imports from 556cda320bfb and a3d6cf497e74. *)
Theorem frame_reachable_taint_drop:
  (!root ctx large_stk PG G large func inst s.
     frame_reachable T root ctx large_stk PG G large func inst s ==>
     ?small_stk small.
       frame_reachable F root ctx small_stk PG G small func inst s /\
       taint_le $SUBSET small large /\
       LIST_REL (\low high. high = low with cf_tvar := high.cf_tvar)
                small_stk large_stk) /\
  (!Qlarge Qsmall root ctx large_stk PG G large func inst s.
     (!H low high fun' j u.
        taint_le $SUBSET low high /\ Qlarge H high fun' j u ==>
        Qsmall H low fun' j u) /\
     frame_reachable_while T Qlarge root ctx large_stk PG G large func inst s ==>
     ?small_stk small.
       frame_reachable_while F Qsmall root ctx small_stk PG G small func inst s /\
       taint_le $SUBSET small large /\
       LIST_REL (\low high. high = low with cf_tvar := high.cf_tvar)
                small_stk large_stk)
Proof
  ACCEPT_TAC calleeEntryTaintDropTheory.frame_reachable_taint_drop
QED

Theorem o2_callee_entry_taint_drop:
  !lo ctx vs.
    ptr_discipline_of T o2_ptr_ok lo ctx vs ==>
    ptr_discipline_of F o2_ptr_ok lo ctx vs
Proof
  simp[ptr_discipline_of_run_ok, ptr_run_ok_def] >>
  metis_tac[SIMP_RULE (srw_ss()) []
    (Q.INST [`cut` |-> `\s. T`] calleeEntryTaintDropTheory.reachable_ptr_state_down)]
QED

Theorem o2_src_inv_taint_drop:
  !D C vs.
    src_inv_of T o2_ptr_ok D C vs ==> src_inv_of F o2_ptr_ok D C vs
Proof
  simp[src_inv_of_def] >>
  metis_tac[o2_callee_entry_taint_drop,
    List.nth (CONJUNCTS (SPEC_ALL calleeEntryTaintDropTheory.callee_entry_taint_drop), 1)]
QED

Triviality m2v_frame_reachable_to_false:
  frame_reachable mode vs C stk PG G tn fn i s ==>
  ?low small. frame_reachable F vs C low PG G small fn i s /\
    LIST_REL (\f g. g = f with cf_tvar := g.cf_tvar) low stk
Proof
  Cases_on `mode` >> strip_tac
  >- metis_tac[CONJUNCT1 frame_reachable_taint_drop] >>
  qexistsl_tac [`stk`, `tn`] >> simp[LIST_REL_EL_EQN]
QED

Triviality m2v_supply_filter_opcode:
  ~MEM op [MLOAD; MSTORE; RETURN; ASSIGN] ==>
  FILTER (\j. j.inst_opcode = op)
    (FST (m2v_rewrite_inst_supply promos su i)) =
  FILTER (\j. j.inst_opcode = op) [i]
Proof
  strip_tac >> simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def]) >> metis_tac[]
QED

Triviality m2v_supply_filter_insts_opcode:
  !xs su.
    ~MEM op [MLOAD; MSTORE; RETURN; ASSIGN] ==>
    FILTER (\j. j.inst_opcode = op) (FST (m2v_rewrite_insts_supply promos su xs)) =
    FILTER (\j. j.inst_opcode = op) xs
Proof
  Induct >> simp[m2v_rewrite_insts_supply_def] >> rpt strip_tac >>
  Cases_on `m2v_rewrite_inst_supply promos su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply promos su1 xs` >>
  mp_tac (Q.INST [`i` |-> `h:instruction`, `su` |-> `su:ir_supply`]
    m2v_supply_filter_opcode) >>
  simp[FILTER_APPEND_DISTRIB] >> strip_tac >>
  first_x_assum (qspec_then `su1` mp_tac) >> simp[] >> rw[]
QED

Triviality m2v_supply_call_layout:
  ^(bnorm ``(^m2v_Tf fn).fn_call_abi = fn.fn_call_abi /\
    callLayoutDefs$fn_user_param_insts (^m2v_Tf fn) = callLayoutDefs$fn_user_param_insts fn``)
Proof
  Cases_on `fn.fn_blocks` >>
  simp[m2v_transform_function_supply_raw_def, m2v_rewrite_blocks_supply_def,
       callLayoutDefsTheory.fn_user_param_insts_def, callLayoutDefsTheory.fn_entry_insts_def, entry_block_def] >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) (fsup fn) h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) su1 t` >>
  qspecl_then [`h.bb_instructions`, `fsup fn`] mp_tac
    (Q.INST [`op` |-> `PARAM`, `promos` |-> `m2v_promo_list (fn:ir_function)`]
      m2v_supply_filter_insts_opcode) >>
  simp[]
QED

Triviality m2v_callee_entry_taint_growth:
  ^(bnorm ``(!v. MEM (Var v) i.inst_operands ==> v NOTIN fresh) ==>
    ?extra.
      callee_entry_taint b G tn callee i =
        (tn with t_var := FEMPTY) with t_mem := tn.t_mem UNION extra /\
      callee_entry_taint b (DRESTRICT G (COMPL fresh)) tg (^m2v_Tf callee) i =
        (tg with t_var := FEMPTY) with t_mem := tg.t_mem UNION extra``)
Proof
  strip_tac >>
  `callLayoutDefs$invoke_memory_return_buffer_operand (^(bnorm ``^m2v_Tf callee``)) i =
    callLayoutDefs$invoke_memory_return_buffer_operand callee i` by
    simp[callLayoutDefsTheory.invoke_memory_return_buffer_operand_def, m2v_supply_call_layout] >>
  Cases_on `b` >> simp[callee_entry_taint_def]
  >| [ALL_TAC, qexists_tac `{}` >> simp[taint_component_equality]] >>
  Cases_on `callLayoutDefs$invoke_memory_return_buffer_operand callee i` >> simp[]
  >- (qexists_tac `{}` >> simp[]) >>
  rename1 `op_prov G buf` >>
  `MEM buf i.inst_operands` by
    (qpat_x_assum `callLayoutDefs$invoke_memory_return_buffer_operand callee i = SOME buf` mp_tac >>
     simp[callLayoutDefsTheory.invoke_memory_return_buffer_operand_def, AllCaseEqs()] >> strip_tac >> simp[]) >>
  `op_prov (DRESTRICT G (COMPL fresh)) buf = op_prov G buf` by
    (Cases_on `buf` >> simp[op_prov_def, FLOOKUP_DRESTRICT] >> metis_tac[]) >>
  Cases_on `op_prov G buf` >> simp[]
  >- (qexists_tac `{}` >> simp[]) >>
  qexists_tac `range_bytes [x]` >> simp[]
QED

Triviality m2v_entry_agree_grow:
  taint_agree dyn D X tn s t ==>
  taint_agree dyn D X (tn with t_mem := tn.t_mem UNION extra) s t
Proof
  simp[taint_agree_def, o1LowerDloadSharedTheory.ld_shared_agree_def, op_taint_def] >> metis_tac[]
QED

Triviality m2v_prefix_call_entry_mode:
  ^m2v_prefix_call_entry_mode_statement
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `frame_reachable b vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  drule_then strip_assume_tac m2v_frame_reachable_to_false >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `active_inst fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, contextRawReachableTheory.raw_reachable_active] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee /\ first_block_no_phi callee` by
    fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all_then mp_tac decode_stop_head_opcode >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of b o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while b _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `!oper. MEM oper ops ==> MEM oper i.inst_operands` by
    (qpat_assum `decode_invoke i = _`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [decode_invoke_def, AllCaseEqs()]) >>
     simp[]) >>
  qabbrev_tac `tr = t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` >>
  `eval_operands ops t = SOME args` by
    (`eval_operands ops s = eval_operands ops t` suffices_by simp[] >>
     irule o1ContractCfgNormTheory.supply_eval_operands_cong >> rpt strip_tac >>
     rename1 `MEM oper ops` >> `MEM oper i.inst_operands` by metis_tac[] >>
     `eval_operand oper s = eval_operand oper tr` by
       metis_tac[taint_ok_invoke_operand, taint_agree_operand_clean] >>
     `!v. oper = Var v ==> v NOTIN m2v_fresh_vars fn` by metis_tac[] >>
     fs[Abbr `tr`, m2v_eval_restricted]) >>
  qabbrev_tac `callee' = ^(bnorm ``^m2v_Tf callee``)` >>
  `lookup_function nm C'.ctx_functions = SOME callee'` by
    (qpat_assum `C' = _` SUBST1_TAC >>
     qspecl_then [`nm`, `C.ctx_functions`, `^(bnorm ``^m2v_Tf``)`]
       mp_tac lookup_function_map >> simp[Abbr `callee'`, m2v_supply_first_label]) >>
  drule_then strip_assume_tac (CONJUNCT1 m2v_setup_entry) >>
  `callee'.fn_blocks <> [] /\
    (HD callee'.fn_blocks).bb_label = (HD callee.fn_blocks).bb_label` by
    (irule m2v_entry_label_heads >> qexists_tac `cs.vs_current_bb` >>
     simp[Abbr `callee'`, m2v_supply_first_label]) >>
  `?ct. setup_callee callee' args tr = SOME ct` by
    (irule (CONJUNCT2 m2v_setup_entry) >>
     simp[Abbr `callee'`, m2v_supply_first_label]) >>
  pop_assum strip_assume_tac >>
  `setup_callee callee' args t = SOME ct` by fs[Abbr `tr`, m2v_setup_ignores_vars] >>
  qpat_assum `setup_callee callee' args tr = SOME ct`
    (strip_assume_tac o MATCH_MP (CONJUNCT1 m2v_setup_entry)) >>
  `ct.vs_current_bb = cs.vs_current_bb` by
    fs[Abbr `callee'`, m2v_supply_first_label] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`, `lbl` |-> `cs.vs_current_bb`] m2v_supply_entry_blocks) >>
  impl_tac >- simp[] >> strip_tac >>
  `enters_block callee cs cs /\ enters_block callee' ct ct` by
    (simp[Abbr `callee'`] >> metis_tac[m2v_enters_no_phi]) >>
  `?first. active_inst callee first cs` by
    (rename1 `lookup_block cs.vs_current_bb callee.fn_blocks = SOME cb` >>
     `MEM cb callee.fn_blocks` by metis_tac[lookup_block_MEM] >>
     qexists_tac `HD cb.bb_instructions` >> simp[active_inst_def] >>
     qexists_tac `cb` >> fs[wf_function_def, bb_well_formed_def, LENGTH_NON_NIL, EL] >>
     metis_tac[]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `frame = <|cf_fn := fn; cf_inst := i; cf_state := s;
       cf_params := PG; cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `entry = callee_entry_taint b G tn callee i` >>
  qabbrev_tac `entry' = callee_entry_taint b (DRESTRICT G (COMPL (m2v_fresh_vars fn))) tg callee' i` >>
  `frame_reachable_while b ^m2v_Q vs C (frame::stk) (MAP (op_prov G) ops) FEMPTY
      entry callee first cs` by
    (simp[Abbr `frame`, Abbr `entry`] >> irule frame_reachable_while_call >>
     simp[] >> metis_tac[]) >>
  `?extra. entry = (tn with t_var := FEMPTY) with t_mem := tn.t_mem UNION extra /\
           entry' = (tg with t_var := FEMPTY) with t_mem := tg.t_mem UNION extra` by
    (simp[Abbr `entry`, Abbr `entry'`, Abbr `callee'`] >>
     irule m2v_callee_entry_taint_growth >> simp[]) >>
  pop_assum strip_assume_tac >>
  `tn.t_mem SUBSET entry.t_mem` by simp[SUBSET_DEF] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn'` |-> `callee':ir_function`] taint_agree_setup_callee) >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn s stk``))
    (tn with t_var := FEMPTY) cs ct` by metis_tac[optionTheory.SOME_11] >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn s stk``))
    entry cs ct` by
    (mp_tac (Q.INST [`tn` |-> `tn with t_var := FEMPTY`, `extra` |-> `extra`,
        `dyn` |-> `ctx_has_dalloca C`, `X` |-> `^(bnorm ``^m2v_promoted_bytes fn s stk``)`,
        `s` |-> `cs`, `t` |-> `ct`, `D` |-> `D:dead`] m2v_entry_agree_grow) >>
     simp[]) >>
  `ct with vs_vars := FEMPTY = ct` by simp[venom_state_component_equality] >>
  `^(bnorm ``^m2v_promoted_bytes callee cs (frame::stk)``) =
   ^(bnorm ``^m2v_promoted_bytes fn s stk``)` by
    simp[Abbr `frame`, EXTENSION, in_promoted_region_def] >>
  conj_tac >- fs[Abbr `callee'`] >> conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`ct`, `first`] >>
  qpat_assum `Abbrev (callee' = _)`
    (fn th => ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  simp[Abbr `frame`, FLOOKUP_DRESTRICT, DRESTRICT_FEMPTY,
       allocas_non_overlapping_empty, m2v_entry_promoted_unbound, lookup_var_def, op_taint_def] >>
  rpt conj_tac
  >- (gen_tac >> Cases_on `v IN m2v_fresh_vars fn` >> simp[FLOOKUP_DRESTRICT])
  >- (qexistsl_tac [`tn`, `tg`] >> simp[] >>
      conj_tac >-
        qpat_assum `!v. v NOTIN m2v_fresh_vars fn ==> _`
          (ACCEPT_TAC o SIMP_RULE (srw_ss()) [op_taint_def]) >>
      qpat_assum `!ao pvar addr. _ ==> op_taint tg _ SUBSET _` mp_tac >>
      simp[lookup_var_def, op_taint_def, mem_word_taint_def, SUBSET_DEF] >> metis_tac[])
  >- (qpat_assum `!ao pvar addr. _ /\ _ /\ IS_SOME (lookup_var pvar t) ==> _` mp_tac >>
      simp[lookup_var_def, mload_def, word_agree_except_def] >> metis_tac[])
  >- (irule LIST_REL_mono >> qpat_assum `LIST_REL _ stk stk'` (irule_at Any) >>
      simp[lookup_var_def, mload_def, op_taint_def, word_agree_except_def,
           mem_word_taint_def, SUBSET_DEF] >> metis_tac[])
  >- (qpat_assum `entry = _` (fn eq =>
        qpat_assum `taint_agree _ _ _ entry cs ct` (ACCEPT_TAC o REWRITE_RULE [eq]))) >>
  qx_gen_tac `byte` >> disch_tac >>
  qpat_assum `!x. x IN tg.t_mem /\ _ ==> _` (qspec_then `byte` mp_tac) >>
  simp[] >> metis_tac[]
QED

Triviality m2v_external_call_ok:
  taint_agree (ctx_has_dalloca C) D X tn s t /\ taint_ok fn tn inst s /\
  (!off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
     read_memory off len s = read_memory off len t) /\
  (LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
     accounts_agree_except D s.vs_accounts t.vs_accounts /\
     transient_agree_except D s.vs_transient t.vs_transient) /\
  MEM inst.inst_opcode [CALL; STATICCALL] /\ step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst t = OK t' /\
    taint_agree (ctx_has_dalloca C) D X (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (drule taint_agree_external_operands >> disch_then drule >> fs[MEM]) >>
  `!(gas:256 word) addr value ao az (ro:256 word) (rs:256 word) static.
     exec_ext_call inst s gas addr value ao az ro rs static = OK s' ==>
     accounts_agree_except D s.vs_accounts t.vs_accounts /\
     transient_agree_except D s.vs_transient t.vs_transient` by
    (rpt gen_tac >> disch_tac >>
     qpat_assum `LENGTH s.vs_requests < LENGTH s'.vs_requests ==> _` irule >>
     qpat_x_assum `exec_ext_call _ _ _ _ _ _ _ _ _ _ = _` mp_tac >>
     simp[exec_ext_call_def, Excl "consume_call_outcome_eq"] >>
     pairarg_tac >> simp[AllCaseEqs(), update_var_def] >> strip_tac >>
     gvs[venomCallOracleDefsTheory.consume_call_outcome_eq, extCallOracleTheory.record_request_def, MEM]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by metis_tac[taint_agree_call_ctx] >>
  fs[MEM] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(),
    Excl "consume_call_outcome_eq"] >>
  `read_memory (w2n ao) (w2n as_) s = read_memory (w2n ao) (w2n as_) t` by
    (first_x_assum irule >>
     gvs[source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  drule_at (Pat `exec_ext_call _ _ _ _ _ _ _ _ _ _ = _`) taint_agree_exec_ext_call >>
  disch_then drule >>
  (impl_tac >- (simp[Excl "consume_call_outcome_eq"] >>
    first_x_assum irule >> goal_assum (drule_at Any))) >>
  strip_tac >> gvs[Excl "consume_call_outcome_eq"] >>
  drule_at (Pat `consume_call_outcome _ _ _ _ = _`) taint_agree_call_mask >>
  disch_then (qspecl_then [`tn`, `out`, `inst`] mp_tac) >>
  (impl_tac >- (simp[out_taint_def, source_memory_write_ranges_def,
    memory_range_of_operands_def, venomCallOracleDefsTheory.venom_call_request_def] >> gvs[])) >>
  disch_then SUBST1_TAC >> gvs[venomCallOracleDefsTheory.venom_call_request_def, Excl "consume_call_outcome_eq"]
QED

Triviality m2v_external_delegatecall_ok:
  taint_agree (ctx_has_dalloca C) D X tn s t /\ taint_ok fn tn inst s /\
  (!off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
     read_memory off len s = read_memory off len t) /\
  (LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
     accounts_agree_except D s.vs_accounts t.vs_accounts /\
     transient_agree_except D s.vs_transient t.vs_transient) /\
  inst.inst_opcode = DELEGATECALL /\ step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst t = OK t' /\
    taint_agree (ctx_has_dalloca C) D X (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> irule taint_agree_external_operands >>
     qpat_assum `taint_agree _ _ _ _ _ _` (irule_at Any) >>
     (gvs [taint_ok_def] >> metis_tac [])) >>
  gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `read_memory (w2n ao) (w2n as_) s =
   read_memory (w2n ao) (w2n as_) t` by
    (first_x_assum irule >>
     gvs[source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  `accounts_agree_except D s.vs_accounts t.vs_accounts /\
   transient_agree_except D s.vs_transient t.vs_transient` by
    (qpat_assum `LENGTH s.vs_requests < LENGTH s'.vs_requests ==> _` irule >>
     qpat_x_assum `exec_delegatecall _ _ _ _ _ _ _ _ = OK s'` mp_tac >>
     simp[exec_delegatecall_def, Excl "consume_call_outcome_eq"] >>
     pairarg_tac >> simp[AllCaseEqs(), update_var_def] >> strip_tac >>
     gvs[venomCallOracleDefsTheory.consume_call_outcome_eq, extCallOracleTheory.computed_precompile_def,
         extCallOracleTheory.record_request_def]) >>
  drule_all taint_agree_exec_delegatecall >> strip_tac >> gvs[] >>
  `step_taint inst s (update_var out w r) tn =
     tn with <|t_mem := tn.t_mem DIFF
        {i | w2n ro <= i /\ i < w2n ro + LENGTH (TAKE (w2n rs) r.vs_returndata)};
      t_stor := if adopt_guard s.vs_call_ctx.cc_static s r (HD s.vs_outcomes).co_success
        then {} else tn.t_stor;
      t_trans := if adopt_guard s.vs_call_ctx.cc_static s r (HD s.vs_outcomes).co_success
        then {} else tn.t_trans;
      t_var := set_var_taint tn.t_var [out] {}|>` by
    (irule taint_agree_delegatecall_mask >>
     simp[out_taint_def, source_memory_write_ranges_def,
       memory_range_of_operands_def] >> gvs[]) >> simp[]
QED

Triviality m2v_external_create_ok:
  taint_agree (ctx_has_dalloca C) D X tn s t /\ taint_ok fn tn inst s /\
  (!off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
     read_memory off len s = read_memory off len t) /\
  (LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
     accounts_agree_except D s.vs_accounts t.vs_accounts /\
     transient_agree_except D s.vs_transient t.vs_transient) /\
  MEM inst.inst_opcode [CREATE; CREATE2] /\ step_inst_base inst s = OK s' ==>
  ?t'. step_inst_base inst t = OK t' /\
    taint_agree (ctx_has_dalloca C) D X (step_taint inst s s' tn) s' t'
Proof
  strip_tac >>
  `inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  drule_all_then strip_assume_tac lowerDloadPtrCreateInterfacesTheory.ld_create_step_request_growth >>
  `accounts_agree_except D s.vs_accounts t.vs_accounts /\
   transient_agree_except D s.vs_transient t.vs_transient` by metis_tac[] >>
  `!op. MEM op inst.inst_operands ==> eval_operand op s = eval_operand op t` by
    (drule taint_agree_external_operands >> disch_then drule >> fs[MEM]) >>
  `s.vs_call_ctx = t.vs_call_ctx` by metis_tac[taint_agree_call_ctx] >>
  `IS_SOME (eval_operands inst.inst_operands s) =
   IS_SOME (eval_operands inst.inst_operands t)` by
    (irule o1LowerDloadOpaqueTheory.eval_operands_defined_iff >> simp[]) >>
  fs[MEM] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `read_memory (w2n offset) (w2n sz) s =
   read_memory (w2n offset) (w2n sz) t` by
    (first_x_assum irule >>
     gvs[source_memory_read_ranges_def, memory_range_of_operands_def]) >>
  drule_all taint_agree_exec_create >> strip_tac >>
  gvs[Excl "consume_create_outcome_eq"] >>
  `MEM inst.inst_opcode [CREATE;CREATE2]` by simp[] >>
  `step_taint inst s (update_var out w r) tn =
     tn with <|t_var := set_var_taint tn.t_var [out] {};
       t_stor := if s.vs_call_ctx.cc_static then tn.t_stor else {};
       t_trans := if s.vs_call_ctx.cc_static then tn.t_trans else {}|>` by
    (drule_all lowerDloadPtrCreateInterfacesTheory.dload_create_taint_after_consume >>
     simp[out_taint_def, MEM]) >> simp[]
QED

Triviality m2v_external_step_mode:
  taint_agree (ctx_has_dalloca C) D X tn s t /\ taint_ok fn tn inst s /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  (!off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
     read_memory off len s = read_memory off len t) /\
  (!u. step_inst_base inst s = OK u /\ LENGTH s.vs_requests < LENGTH u.vs_requests ==>
     accounts_agree_except D s.vs_accounts t.vs_accounts /\
     transient_agree_except D s.vs_transient t.vs_transient) /\
  step_inst_base inst s = r /\ terminates r ==>
  (!u. r = OK u ==>
        ?v. step_inst_base inst t = OK v /\
            taint_agree (ctx_has_dalloca C) D X (mode_step_taint b inst s u tn) u v) /\
  (!v u. r = IntRet v u ==>
        ?w. step_inst_base inst t = IntRet v w /\
            taint_agree (ctx_has_dalloca C) D X tn u w) /\
  (!u. r = Halt u ==>
        ?v. step_inst_base inst t = Halt v /\ dead_result_rel D (Halt u) (Halt v)) /\
  (!a u. r = Abort a u ==> ?v. step_inst_base inst t = Abort a v)
Proof
  strip_tac >>
  `inst.inst_opcode <> ALLOCA` by fs[MEM] >>
  simp[mode_step_taint_non_alloca] >> conj_tac
  >- (rpt strip_tac >>
      Cases_on `MEM inst.inst_opcode [CALL; STATICCALL]`
      >- (irule m2v_external_call_ok >> metis_tac[]) >>
      Cases_on `inst.inst_opcode = DELEGATECALL`
      >- (irule m2v_external_delegatecall_ok >> metis_tac[]) >>
      irule m2v_external_create_ok >> fs[MEM] >> metis_tac[]) >>
  conj_tac
  >- (rpt strip_tac >>
      Cases_on `MEM inst.inst_opcode [CALL; STATICCALL]`
      >- metis_tac[taint_agree_call_not_terminal] >>
      Cases_on `inst.inst_opcode = DELEGATECALL`
      >- metis_tac[taint_agree_delegatecall_not_terminal] >>
      fs[MEM] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_not_IntRet]) >>
  conj_tac
  >- (rpt strip_tac >>
      Cases_on `MEM inst.inst_opcode [CALL; STATICCALL]`
      >- metis_tac[taint_agree_call_not_terminal] >>
      Cases_on `inst.inst_opcode = DELEGATECALL`
      >- metis_tac[taint_agree_delegatecall_not_terminal] >>
      fs[MEM] >> gvs[step_inst_base_opcode_eqs, AllCaseEqs(), exec_create_not_Halt]) >>
  rpt strip_tac >>
  `step_inst_base inst s = Abort a u` by simp[] >>
  Cases_on `MEM inst.inst_opcode [CALL; STATICCALL]`
  >- (drule_all taint_agree_call_abort >> simp[]) >>
  Cases_on `inst.inst_opcode = DELEGATECALL`
  >- (drule_all taint_agree_delegatecall_abort >> simp[]) >>
  `MEM inst.inst_opcode [CREATE; CREATE2]` by fs[MEM] >>
  drule_all taint_agree_create_abort >> simp[]
QED

Triviality m2v_external_read_mode:
  frame_reachable F vs C low PG G small fn inst s /\
  ptr_discipline_of F o2_ptr_ok lo C vs /\ vs.vs_allocas = FEMPTY /\
  active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  taint_ok fn tn inst s /\ taint_agree (ctx_has_dalloca C) D X tn s t /\
  (!off len i. MEM (off,len) (source_memory_read_ranges inst s) /\
               off <= i /\ i < off + len ==> i NOTIN X) ==>
  !off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
    read_memory off len s = read_memory off len t
Proof
  strip_tac >>
  `frame_reachable_while F ^m2v_Q vs C low PG G small fn inst s /\
    ~decode_stop G small fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `~in_revert_forward fn s` by
    (rw[in_revert_forward_def] >>
     `get_instruction bb s.vs_inst_idx = SOME inst` by
       metis_tac[frameJointRevertTheory.forwarding_active_lookup] >>
     strip_tac >> drule_all memSafeRunTheory.revert_forward_at_opcode >> fs[MEM]) >>
  rpt strip_tac >> irule read_memory_eq_from_bytes >> rpt strip_tac >>
  `off <= off + q /\ off + q < off + len` by decide_tac >>
  irule taint_agree_memory >>
  qpat_assum `taint_agree _ _ _ _ _ _` (irule_at Any) >> conj_tac
  >- metis_tac[] >>
  conj_tac >-
    (strip_tac >> qpat_assum `taint_ok fn tn inst s`
       (qspecl_then [`off`, `len`, `off + q`] mp_tac o
        CONJUNCT2 o REWRITE_RULE [taint_ok_def]) >>
     impl_tac >- metis_tac[] >> fs[MEM]) >>
  irule (Q.INST_TYPE [`:'a` |-> `:string -> num -> bool`] ld_frame_reachable_read_byte_window) >>
  qpat_assum `frame_reachable_while F _ vs C low PG G small fn inst s` (irule_at Any) >>
  qpat_assum `ptr_discipline_of F o2_ptr_ok lo C vs` (irule_at Any) >>
  qexistsl_tac [`off`, `len`] >> simp[]
QED

Triviality m2v_external_request_snapshots_mode:
  frame_reachable b vs C stk PG G tn fn inst s /\ active_inst fn inst s /\
  taint_within b D C vs /\ inst.inst_opcode <> INVOKE /\
  taint_agree dyn D X tn s t /\ step_inst_base inst s = OK s' /\
  LENGTH s.vs_requests < LENGTH s'.vs_requests ==>
  accounts_agree_except D s.vs_accounts t.vs_accounts /\
  transient_agree_except D s.vs_transient t.vs_transient
Proof
  strip_tac >>
  `step_inst 0 C inst s = OK s'` by simp[step_inst_non_invoke] >>
  `tn.t_stor SUBSET D.d_stor s.vs_call_ctx.cc_address
      (s.vs_accounts s.vs_call_ctx.cc_address).storage /\
   tn.t_trans SUBSET D.d_trans s.vs_call_ctx.cc_address
      (s.vs_transient s.vs_call_ctx.cc_address)` by
    (qpat_assum `taint_within _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [taint_within_def]) >>
     metis_tac[]) >>
  drule taint_agree_shared >>
  metis_tac[o1LowerDloadSharedTheory.ld_shared_accounts_observe,
            o1LowerDloadSharedTheory.ld_shared_transient_observe]
QED

Triviality m2v_reached_taint_ok:
  src_inv_of b o2_ptr_ok D C vs /\
  frame_reachable_while b ^m2v_Q vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s ==> taint_ok fn tn inst s
Proof
  simp[src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >>
  metis_tac[]
QED

Triviality m2v_external_step_from_visit_mode:
  src_inv_of b o2_ptr_ok D C vs /\
  frame_reachable_while b ^m2v_Q vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\ vs.vs_allocas = FEMPTY /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  taint_agree (ctx_has_dalloca C) D X tn s t /\
  (!off len i. MEM (off,len) (source_memory_read_ranges inst s) /\
               off <= i /\ i < off + len ==> i NOTIN X) /\
  step_inst_base inst s = r /\ terminates r ==>
  (!u. r = OK u ==>
        ?v. step_inst_base inst t = OK v /\
            taint_agree (ctx_has_dalloca C) D X (mode_step_taint b inst s u tn) u v) /\
  (!v u. r = IntRet v u ==>
        ?w. step_inst_base inst t = IntRet v w /\
            taint_agree (ctx_has_dalloca C) D X tn u w) /\
  (!u. r = Halt u ==>
        ?v. step_inst_base inst t = Halt v /\ dead_result_rel D (Halt u) (Halt v)) /\
  (!a u. r = Abort a u ==> ?v. step_inst_base inst t = Abort a v)
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  drule_then strip_assume_tac m2v_frame_reachable_to_false >>
  `src_inv_of F o2_ptr_ok D C vs` by
    (Cases_on `b` >> metis_tac[o2_src_inv_taint_drop]) >>
  `frame_reachable_while b ^m2v_Q vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn inst s` by metis_tac[m2v_reached_taint_ok] >>
  `?lo. ptr_discipline_of F o2_ptr_ok lo C vs` by metis_tac[src_inv_of_def] >>
  pop_assum strip_assume_tac >>
  `taint_within b D C vs` by fs[src_inv_of_def] >>
  `inst.inst_opcode <> INVOKE` by fs[MEM] >>
  `!off len. MEM (off,len) (source_memory_read_ranges inst s) ==>
     read_memory off len s = read_memory off len t` by
    metis_tac[m2v_external_read_mode] >>
  irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] m2v_external_step_mode) >> simp[] >>
  conj_tac >-
    (gen_tac >> strip_tac >>
     `step_inst_base inst s = OK u` by fs[] >>
     metis_tac[m2v_external_request_snapshots_mode]) >>
  qexists_tac `fn` >> simp[]
QED

val m2v_project = ``\fn (t:venom_state).
  t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))``

Triviality m2v_external_source_progress_mode:
  ^(bnorm ``^(m2v_hyps_at m2v_mode) /\
    ^(m2v_pair_at m2v_mode) vs C D stk stk' PG G tn tg fn inst s t /\
    MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
    step_inst_base (^m2v_Ti fn inst) t = OK te ==>
    terminates (step_inst_base inst s)``)
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn inst s` by (fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst_wf inst` by metis_tac[fn_inst_wf_MEM] >>
  `(!v. MEM (Var v) inst.inst_operands ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. MEM v inst.inst_outputs ==> v NOTIN m2v_fresh_vars fn)` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  `frame_reachable_while b ^m2v_Q vs C stk PG G tn fn inst s /\ ~decode_stop G tn fn s` by
    (irule frame_reachable_while_not_decode_stop >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn inst s` by metis_tac[m2v_reached_taint_ok] >>
  `^(bnorm ``^m2v_Ti fn inst``) = inst` by (irule m2v_supply_kept >> fs[MEM]) >>
  `^(bnorm ``step_inst_base inst (^m2v_project fn t) = OK (^m2v_project fn te)``)` by
    (irule m2v_kept_restrict_step >> fs[]) >>
  `inst.inst_opcode <> INVOKE /\ inst.inst_opcode <> DRET` by fs[MEM] >>
  irule (Q.INST_TYPE [`:'a` |-> `:ir_function`] dse_kept_step_terminates) >>
  simp[] >>
  qexistsl_tac [`D`, `^(bnorm ``^m2v_promoted_bytes fn s stk``)`, `ctx_has_dalloca C`, `fn`,
                `^(bnorm ``^m2v_project fn t``)`, `tn`] >>
  fs[passSimulationDefsTheory.terminates_def]
QED

Triviality m2v_resume_geometry:
  frame_reachable_while mode ^m2v_Q vs C (sf::rest) PG G tn fn i s /\
  step_inst fuel C i s = IntRet ret s /\
  o1_ctx_shape_at ShapeO2 C /\
  o1_initial_state_ok vs /\ vs.vs_fmp = vs.vs_initial_fmp /\
  code_layout_valid vs /\ src_inv_of mode o2_ptr_ok D C vs ==>
  active_inst fn i s /\
  active_inst sf.cf_fn sf.cf_inst sf.cf_state /\ sf.cf_inst.inst_opcode = INVOKE /\
  sf.cf_state.vs_call_ctx = s.vs_call_ctx /\
  sf.cf_state.vs_alloca_next <= s.vs_alloca_next /\
  sf.cf_state.vs_initial_fmp = s.vs_initial_fmp /\
  allocas_non_overlapping sf.cf_state /\
  (!byte. in_promoted_region fn s byte ==>
    ~(byte < sf.cf_state.vs_alloca_next \/
      ctx_has_dalloca C /\ w2n sf.cf_state.vs_initial_fmp <= byte)) /\
  (!f. MEM f rest ==> f.cf_state.vs_alloca_next <= sf.cf_state.vs_alloca_next /\
                       f.cf_state.vs_initial_fmp = sf.cf_state.vs_initial_fmp)
Proof
  strip_tac >>
  drule_then (strip_assume_tac o MATCH_MP m2v_frame_reachable_to_false)
    frame_reachable_while_unrestricted >>
  Cases_on `low` >> fs[LIST_REL_def] >>
  rename1 `frame_reachable F vs C (lf::low) PG G small fn i s` >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  drule_all_then strip_assume_tac frameRawProjectionTheory.frame_reachable_prefix_stack >>
  `active_inst fn i s` by metis_tac[frameExecutionPrefixTheory.execution_prefix_active] >>
  `active_inst lf.cf_fn lf.cf_inst lf.cf_state /\ lf.cf_inst.inst_opcode = INVOKE` by
    fs[frameRawProjectionTheory.matched_prefix_stack_def] >>
  `s.vs_call_ctx = lf.cf_state.vs_call_ctx` by
    (drule ptrDisciplineCallCtxTheory.ptr_reachable_stack_call_ctx >> simp[]) >>
  `frame_reachable_while F ^m2v_Q vs C (lf::low) PG G small fn i s` by
    (drule_then assume_tac o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes >>
     drule frame_reachable_while_not_decode_stop >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `src_inv_of F o2_ptr_ok D C vs` by
    (Cases_on `mode` >> fs[] >> metis_tac[o2_src_inv_taint_drop]) >>
  drule_all_then strip_assume_tac m2v_return_window >>
  `frame_cache_separated (lf::low) s` by
    metis_tac[m2v_ne_cache_separated, o1_initial_state_ok_def] >>
  drule_then assume_tac ptrDisciplineEmptyTaintTheory.frame_reachable_initial_fmp >>
  qpat_x_assum `sf = _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [call_frame_component_equality]) >>
  fs[frame_cache_separated_def] >>
  simp[MEM_EL, PULL_EXISTS] >> gen_tac >> disch_tac >>
  rename1 `k < LENGTH rest` >>
  `(EL k rest).cf_state = (EL k low).cf_state` by
    (fs[LIST_REL_EL_EQN] >>
     qpat_assum `!n. n < LENGTH low ==> EL n rest = _`
       (qspec_then `k` mp_tac) >>
     fs[call_frame_component_equality]) >>
  `k < LENGTH low` by fs[LIST_REL_EL_EQN] >>
  fs[EVERY_EL] >> metis_tac[m2v_saved_frontier_le, EL_MEM]
QED

(* Restore the same two callers after a matched internal return. *)
val m2v_resume_mode = ``mode:bool``

Triviality m2v_resume_call_pair_mode:
  ^(bnorm ``^(m2v_hyps_at m2v_resume_mode) /\ ^(m2v_pair_at m2v_resume_mode) vs C D (sf::rest) (tf::stk') PG G tn tg fn i s t /\
    ~decode_stop G tn fn s /\ step_inst fuel C i s = IntRet ret s /\
    bind_outputs tf.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state tf.cf_state t)) = SOME tr ==>
    ?sr i1.
      bind_outputs sf.cf_inst.inst_outputs ret.iret_values
        (adopt_return_fmp ret (merge_callee_state sf.cf_state s)) = SOME sr /\
      active_inst sf.cf_fn i1 (sr with vs_inst_idx := SUC sf.cf_state.vs_inst_idx) /\
      ^(m2v_pair_at m2v_resume_mode) vs C D rest stk' sf.cf_params
        (DRESTRICT sf.cf_prov (COMPL (set sf.cf_inst.inst_outputs)))
        (tn with t_var := DRESTRICT sf.cf_tvar (COMPL (set sf.cf_inst.inst_outputs)))
        (tg with t_var := DRESTRICT tf.cf_tvar (COMPL (set tf.cf_inst.inst_outputs)))
        sf.cf_fn i1 (sr with vs_inst_idx := SUC sf.cf_state.vs_inst_idx)
                     (tr with vs_inst_idx := SUC tf.cf_state.vs_inst_idx)``)
Proof
  strip_tac >>
  qpat_x_assum `LIST_REL _ (sf::rest) (tf::stk')`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [LIST_REL_def]) >>
  `frame_reachable mode vs C (sf::rest) PG G tn fn i s` by
    metis_tac[frame_reachable_while_unrestricted] >>
  drule_all_then strip_assume_tac m2v_resume_geometry >>
  `EVERY (\f. MEM f.cf_fn C.ctx_functions) (sf::rest)` by
    (drule frame_reachable_functions_member >> simp[]) >>
  `MEM sf.cf_fn C.ctx_functions` by fs[] >>
  `wf_function sf.cf_fn /\ ssa_form sf.cf_fn /\ m2v_fresh_names_disjoint sf.cf_fn`
    by metis_tac[m2v_row8_source_facts] >>
  `ALL_DISTINCT (fn_labels sf.cf_fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn` |-> `sf.cf_fn`, `s` |-> `sf.cf_state`, `inst` |-> `sf.cf_inst`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  `!v. MEM v sf.cf_inst.inst_outputs ==> v NOTIN m2v_fresh_vars sf.cf_fn`
    by metis_tac[m2v_inst_names_not_fresh] >>
  `?sr. bind_outputs sf.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state sf.cf_state s)) = SOME sr` by
    (Cases_on `LENGTH sf.cf_inst.inst_outputs = LENGTH ret.iret_values` >>
     fs[bind_outputs_def]) >>
  pop_assum strip_assume_tac >>
  `sr.vs_current_bb = sf.cf_state.vs_current_bb /\ tr.vs_current_bb = tf.cf_state.vs_current_bb`
    by metis_tac[frameHistoryCfgTheory.return_binding_current_bb] >>
  `?i1. active_inst sf.cf_fn i1 (sr with vs_inst_idx := SUC sf.cf_state.vs_inst_idx)` by
    (irule o1LowerDloadReadinessTheory.ld_nonterminator_successor >> simp[] >>
     qexists_tac `sf.cf_inst` >> simp[is_terminator_def]) >>
  pop_assum strip_assume_tac >>
  qabbrev_tac `sr1 = sr with vs_inst_idx := SUC sf.cf_state.vs_inst_idx` >>
  qabbrev_tac `tr1 = tr with vs_inst_idx := SUC tf.cf_state.vs_inst_idx` >>
  qabbrev_tac `un = tn with t_var := DRESTRICT sf.cf_tvar (COMPL (set sf.cf_inst.inst_outputs))` >>
  `frame_reachable_while mode ^m2v_Q vs C rest sf.cf_params
       (DRESTRICT sf.cf_prov (COMPL (set sf.cf_inst.inst_outputs))) un sf.cf_fn i1 sr1` by
    (simp[Abbr `sr1`, Abbr `un`] >>
     irule frame_reachable_while_ret >> simp[] >> metis_tac[]) >>
  suspend "resume"
QED

Resume m2v_resume_call_pair_mode[resume]:
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes fn s (sf::rest)``)` >>
  qabbrev_tac `Y = ^(bnorm ``^m2v_promoted_bytes sf.cf_fn sf.cf_state rest``)` >>
  `!b. b IN X /\ b NOTIN Y ==> in_promoted_region fn s b` by
    (simp[Abbr `X`, Abbr `Y`, EXISTS_MEM, EVERY_MEM, combinTheory.o_THM] >> metis_tac[]) >>
  `!b. b NOTIN Y /\ b NOTIN tn.t_mem /\
    (b < sf.cf_state.vs_alloca_next \/
     ctx_has_dalloca C /\ w2n sf.cf_state.vs_initial_fmp <= b) ==>
    read_byte b s.vs_memory = read_byte b t.vs_memory` by
    (rpt strip_tac >>
     `b NOTIN X` by metis_tac[] >>
     `b < s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b` by
       metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS] >>
     `read_byte b s.vs_memory = read_byte b
       (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))).vs_memory` by
       (irule taint_agree_memory >> qexistsl_tac [`D`, `X`, `ctx_has_dalloca C`, `tn`] >>
        simp[Abbr `X`]) >> fs[]) >>
  qabbrev_tac `project = \(u:venom_state). u with vs_vars :=
                       DRESTRICT u.vs_vars (COMPL (m2v_fresh_vars sf.cf_fn))` >>
  `bind_outputs sf.cf_inst.inst_outputs ret.iret_values
       (adopt_return_fmp ret (merge_callee_state (project tf.cf_state)
         (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))))) =
     SOME (project tr)` by
    (`bind_outputs sf.cf_inst.inst_outputs ret.iret_values
          (adopt_return_fmp ret (merge_callee_state tf.cf_state t)) = SOME tr` by metis_tac[] >>
     drule_all_then mp_tac m2v_bind_outputs_restrict >>
     Cases_on `ret.iret_adopt_fmp` >>
     simp[Abbr `project`, adopt_return_fmp_def, merge_callee_state_def,
          venom_state_fupdcanon]) >>
  `taint_agree (ctx_has_dalloca C) D Y un sr (project tr)` by
    (mp_tac (Q.INST [`s` |-> `sf.cf_state`, `t` |-> `project tf.cf_state`,
                     `se` |-> `s:venom_state`, `te` |-> `t with vs_vars :=
                         DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))`,
                     `s'` |-> `sr`, `X0` |-> `X`, `X1` |-> `X`, `X` |-> `Y`,
                     `outs` |-> `sf.cf_inst.inst_outputs`, `saved` |-> `saved:taint`,
                     `dyn` |-> `ctx_has_dalloca C`] taint_agree_resume_caller) >>
     impl_tac >- (rpt conj_tac >> fs[Abbr `project`] >> metis_tac[]) >>
     fs[Abbr `un`, Abbr `project`]) >>
  `sf.cf_state.vs_inst_idx = tf.cf_state.vs_inst_idx` by
    (qpat_assum `taint_agree _ D X saved sf.cf_state _`
       (mp_tac o Q.AP_TERM `\v:venom_state. v.vs_inst_idx` o MATCH_MP taint_agree_frame) >>
     simp[]) >>
  `sr1.vs_current_bb = tr1.vs_current_bb` by
    (qpat_assum `taint_agree _ D Y un sr (project tr)`
       (mp_tac o Q.AP_TERM `\v:venom_state. v.vs_current_bb` o MATCH_MP taint_agree_frame) >>
     simp[Abbr `sr1`, Abbr `tr1`, Abbr `project`]) >>
  `taint_agree (ctx_has_dalloca C) D Y un sr1 (project tr1)` by
    (qpat_assum `taint_agree _ D Y un sr (project tr)`
       (mp_tac o Q.INST [`n` |-> `sr1.vs_inst_idx`] o MATCH_MP taint_agree_inst_idx) >>
     asm_simp_tac (srw_ss()) [Abbr `sr1`, Abbr `tr1`, Abbr `project`, venom_state_fupdcanon]) >>
  suspend "pair"
QED

Resume m2v_resume_call_pair_mode[pair]:
  `sr1.vs_inst_idx = tr1.vs_inst_idx` by simp[Abbr `sr1`, Abbr `tr1`] >>
  `sr1.vs_allocas = sf.cf_state.vs_allocas /\
    sr1.vs_alloca_next = sf.cf_state.vs_alloca_next` by
    (simp[Abbr `sr1`] >> metis_tac[return_bind_allocation_frame]) >>
  `sr1.vs_initial_fmp = sf.cf_state.vs_initial_fmp /\
    sr1.vs_memory = s.vs_memory` by
    (qpat_assum `bind_outputs _ _ _ = SOME sr`
       (mp_tac o MATCH_MP o1LowerDloadJointRestoreTheory.ld_bind_outputs_vars_only) >>
     Cases_on `ret.iret_adopt_fmp` >>
     simp[Abbr `sr1`, adopt_return_fmp_def, merge_callee_state_def,
          venom_state_component_equality]) >>
  `^(bnorm ``^m2v_promoted_bytes sf.cf_fn sr1 rest``) = Y` by
    simp[Abbr `Y`, in_promoted_region_def] >>
  `MEM sf.cf_inst (fn_insts sf.cf_fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `!ao pvar sz. MEM (ao,pvar,sz) (m2v_promo_list sf.cf_fn) ==>
    ~MEM ao sf.cf_inst.inst_outputs /\ ~MEM pvar sf.cf_inst.inst_outputs` by
    (rpt gen_tac >> strip_tac >> conj_tac
     >- (disch_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
         rename1 `MEM ai (fn_insts sf.cf_fn)` >>
         `ai = sf.cf_inst` by metis_tac[ssa_alloca_output_unique, MEM] >> gvs[]) >>
     metis_tac[m2v_promo_list_in_fresh_vars]) >>
  `!v. ~MEM v sf.cf_inst.inst_outputs ==>
    lookup_var v sr1 = lookup_var v sf.cf_state /\
    lookup_var v tr1 = lookup_var v tf.cf_state` by
    (rpt strip_tac >> simp[Abbr `sr1`, Abbr `tr1`, lookup_var_def] >>
     imp_res_tac tailMergeStepTheory.bind_outputs_lookup_outside >>
     Cases_on `ret.iret_adopt_fmp` >>
     gvs[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def]) >>
  `alloca_bridge sf.cf_fn sr1` by
    (irule m2v_raw_alloca_bridge >>
     `raw_reachable vs C sf.cf_fn i1 sr1` by
       (qpat_assum `frame_reachable_while mode _ vs C rest _ _ un sf.cf_fn i1 sr1`
          (strip_assume_tac o MATCH_MP m2v_frame_reachable_to_false o
           MATCH_MP frame_reachable_while_unrestricted) >>
        `EVERY wf_function C.ctx_functions` by
          metis_tac[m2v_row8_source_facts, EVERY_MEM] >>
        metis_tac[frameRawProjectionTheory.frame_reachable_raw]) >>
     `!f. MEM f C.ctx_functions ==> wf_function f /\ ssa_form f`
       by metis_tac[m2v_row8_source_facts] >>
     qexistsl_tac [`C`, `i1`, `vs`] >> fs[src_inv_of_def]) >>
  qexistsl_tac [`sr`, `i1`] >>
  simp[] >>
  `!addr. mload addr sr = mload addr s` by fs[mload_def, Abbr `sr1`] >>
  `!b. b IN X /\ b NOTIN Y ==>
    ~(b < sf.cf_state.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b)` by
    metis_tac[] >>
  `!b. b NOTIN Y /\ b IN tg.t_mem /\
      (b < sf.cf_state.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b) ==>
      b IN tn.t_mem` by
    (rpt strip_tac >>
     `b < s.vs_alloca_next \/ ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= b` by
       metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS] >>
     metis_tac[]) >>
  rpt conj_tac
  >- (qpat_assum `LIST_REL _ rest stk'` (mp_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
      REWRITE_TAC [LIST_REL_EL_EQN] >> strip_tac >> simp[] >>
      gen_tac >> strip_tac >> rename1 `n < LENGTH rest` >>
      qpat_assum `!k. k < LENGTH rest ==> _` (qspec_then `n` mp_tac) >>
      impl_tac >- metis_tac[] >>
      BETA_TAC >> disch_then strip_assume_tac >> simp[] >>
      `MEM (EL n rest) rest` by metis_tac[EL_MEM] >> conj_tac
      >- (rename1 `taint_agree _ D X earlier (EL n rest).cf_state _` >>
          rename1 `earlier_tg.t_var = (EL n stk').cf_tvar` >>
          qexistsl_tac [`earlier`, `earlier_tg`] >> simp[Abbr `un`] >>
          conj_tac
          >- (irule m2v_agree_shrink_outside_window >> qexists_tac `X` >>
              simp[] >> rpt strip_tac >>
              metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS]) >>
          first_assum ACCEPT_TAC) >>
      qpat_assum `!ao pvar addr. _ ==> ?w. _` mp_tac >>
      simp[Abbr `un`, arithmeticTheory.ADD_COMM])
  >- (mp_tac (Q.SPECL [`sf.cf_fn`, `bb`, `tf.cf_state.vs_inst_idx`, `tf.cf_state`, `tr1`]
        m2v_pvars_set_step) >>
      `EL tf.cf_state.vs_inst_idx bb.bb_instructions = sf.cf_inst` by
        (qpat_assum `sf.cf_state.vs_inst_idx = tf.cf_state.vs_inst_idx`
           (PURE_REWRITE_TAC o single o SYM) >>
         qpat_assum `get_instruction bb sf.cf_state.vs_inst_idx = SOME sf.cf_inst` mp_tac >>
         simp_tac (srw_ss()) [get_instruction_def, AllCaseEqs()]) >>
      simp[Abbr `tr1`] >> metis_tac[])
  >- (PURE_REWRITE_TAC [allocas_non_overlapping_def] >>
      qpat_assum `sr1.vs_allocas = sf.cf_state.vs_allocas` (ONCE_REWRITE_TAC o single) >>
      qpat_assum `allocas_non_overlapping sf.cf_state`
        (ACCEPT_TAC o REWRITE_RULE [allocas_non_overlapping_def]))
  >- (rpt strip_tac >>
      mp_tac (Q.SPECL [`sf.cf_fn`, `ai`, `ao`, `pvar`, `sz`, `sr1`, `addr`]
        alloca_bridge_entry) >> fs[Abbr `sr1`])
  >- (rpt strip_tac >>
      `lookup_var ao sf.cf_state = SOME addr /\
        lookup_var pvar tr1 = lookup_var pvar tf.cf_state` by metis_tac[] >>
      qpat_assum `!ao pvar addr. _ ==> ?w. _` (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
      simp[Abbr `un`, arithmeticTheory.ADD_COMM] >> metis_tac[])
  >- (simp[Abbr `un`] >> qx_gen_tac `b` >> disch_tac >>
      Cases_on `b IN Y`
      >- (qpat_x_assum `b IN Y` mp_tac >>
          simp[Abbr `Y`, in_promoted_region_def]) >>
      disj1_tac >> fs[Abbr `sr1`] >> metis_tac[])
  >- (rpt strip_tac >>
      qpat_x_assum `!v. _ ==> op_taint saved_tg (Var v) SUBSET op_taint saved (Var v)`
        (qspec_then `v` mp_tac) >>
      Cases_on `MEM v sf.cf_inst.inst_outputs` >>
      simp[Abbr `un`, op_taint_def, FLOOKUP_DRESTRICT])
  >- fs[Abbr `un`]
  >- fs[Abbr `un`]
  >- fs[Abbr `un`]
  >> (rpt strip_tac >>
      `lookup_var ao sf.cf_state = SOME addr /\ ~MEM pvar sf.cf_inst.inst_outputs` by metis_tac[] >>
      qpat_x_assum `!ao pvar addr. _ ==> op_taint saved_tg (Var pvar) SUBSET _`
        (qspecl_then [`ao`, `pvar`, `addr`] mp_tac) >>
      simp[Abbr `un`, op_taint_def, FLOOKUP_DRESTRICT])
QED

Finalise m2v_resume_call_pair_mode[local]

val m2v_resume_call_pair = Q.INST [`mode` |-> `F`] m2v_resume_call_pair_mode

(* Row 5: return to the caller. *)
Triviality m2v_revert_window_after_invoke:
  lookup_block lbl fn.fn_blocks = SOME bb /\
  get_instruction bb k = SOME inst /\ inst.inst_opcode = INVOKE /\
  s.vs_current_bb = lbl /\ s.vs_inst_idx = SUC k ==>
  ~(?b i j. lookup_block s.vs_current_bb fn.fn_blocks = SOME b /\
     revert_forward_pair b i j /\ i < s.vs_inst_idx /\ s.vs_inst_idx <= j)
Proof
  strip_tac >> strip_tac >>
  `b = bb` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `b = bb` SUBST_ALL_TAC >>
  `i <= k /\ k <= j` by decide_tac >>
  drule_all_then mp_tac lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >> simp[]
QED

Theorem m2v_pull_return:
  ^(m2v_pull_row 4)
Proof
  PURE_REWRITE_TAC [pullback_at_def] >> strip_tac >>
  map_every Q.X_GEN_TAC [`tf`, `stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `t`,
                         `ret`, `te`, `tr`, `j1`, `fuel`] >>
  disch_then (CONJUNCTS_THEN2
    (REPEAT_TCL CHOOSE_THEN (CONJUNCTS_THEN2 ASSUME_TAC
      (fn th => let val rel = BETA_RULE th in
        assume_tac rel >> map_every assume_tac (List.take (CONJUNCTS rel, 5)) end)))
    STRIP_ASSUME_TAC) >>
  rename1 `frame_reachable_while F _ vs C stk PG G tn fn i s` >>
  `MEM j.inst_opcode [RET; RETFMP; DRET]` by
    (drule_then ACCEPT_TAC o1ContractSimplifyCfgSrcFrameTheory.step_inst_intret_opcodes) >>
  `~MEM j.inst_opcode [ASSIGN; REVERT; MSTORE; RETURN]` by fs[] >>
  mp_tac (Q.INST [`stk'` |-> `tf::stk'`] m2v_pull_control_pair) >>
  impl_tac >- asm_rewrite_tac[] >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s (tf::stk') PG' G' tg fn' j t``)` kall_tac >>
  strip_tac >> qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `frame_reachable F vs C stk PG G tn fn i s` by metis_tac[frame_reachable_while_unrestricted] >>
  `MEM fn C.ctx_functions /\ EVERY (\f. MEM f.cf_fn C.ctx_functions) stk` by
    drule_then ACCEPT_TAC frame_reachable_functions_member >>
  `EVERY wf_function C.ctx_functions` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `active_inst fn i s` by
    metis_tac[frameRawProjectionTheory.frame_reachable_raw, contextRawReachableTheory.raw_reachable_active] >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `dretDesugarDefs$no_dret fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [o1_ctx_shape_at_def, EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >> simp[o1_fn_shape_at_def]) >>
  `i.inst_opcode <> DRET` by metis_tac[dretDesugarDefsTheory.no_dret_def] >>
  `MEM i.inst_opcode [RET; RETFMP]` by fs[] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[EVERY_MEM, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `~decode_stop G tn fn s` by
    (strip_tac >> drule_all_then mp_tac decode_stop_head_opcode >>
     fs[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss()) [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  `m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  drule_all_then (qspec_then `C:venom_context` strip_assume_tac) m2v_intret_reflect >>
  qpat_x_assum `te = t` SUBST_ALL_TAC >>
  Cases_on `stk`
  >- fs[] >>
  rename1 `frame_reachable_while F _ vs C (sf::rest) PG G tn fn i s` >>
  drule_all_then strip_assume_tac m2v_resume_call_pair >>
  qpat_x_assum `LIST_REL _ (sf::rest) (tf::stk')`
    (strip_assume_tac o BETA_RULE o REWRITE_RULE [LIST_REL_def]) >>
  qabbrev_tac `sr1 = sr with vs_inst_idx := SUC sf.cf_state.vs_inst_idx` >>
  qabbrev_tac `tr1 = tr with vs_inst_idx := SUC tf.cf_state.vs_inst_idx` >>
  qabbrev_tac `un = tn with t_var := DRESTRICT sf.cf_tvar (COMPL (set sf.cf_inst.inst_outputs))` >>
  `wf_function sf.cf_fn` by fs[EVERY_MEM] >>
  `active_inst sf.cf_fn sf.cf_inst sf.cf_state /\ sf.cf_inst.inst_opcode = INVOKE` by
    (qpat_assum `frame_reachable F vs C (sf::rest) PG G tn fn i s`
       (mp_tac o MATCH_MP frame_alias_reachable_invariant) >> simp[]) >>
  `ALL_DISTINCT (fn_labels sf.cf_fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac
    (Q.INST [`fn` |-> `sf.cf_fn`, `s` |-> `sf.cf_state`, `inst` |-> `sf.cf_inst`]
       lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
  `sr.vs_current_bb = sf.cf_state.vs_current_bb` by
    (qpat_assum `bind_outputs sf.cf_inst.inst_outputs _ _ = SOME sr`
       (ACCEPT_TAC o MATCH_MP frameHistoryCfgTheory.return_binding_current_bb)) >>
  `~(?b a z. lookup_block sr1.vs_current_bb sf.cf_fn.fn_blocks = SOME b /\
      revert_forward_pair b a z /\ a < sr1.vs_inst_idx /\ sr1.vs_inst_idx <= z)` by
    (irule m2v_revert_window_after_invoke >>
     fs[Abbr `sr1`] >> metis_tac[]) >>
  `tr1.vs_current_bb = sr1.vs_current_bb /\ tr1.vs_inst_idx = sr1.vs_inst_idx` by
    (qpat_assum `taint_agree _ D _ _ sr1 _` (mp_tac o MATCH_MP taint_agree_frame) >>
     DISCH_THEN (fn th =>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_current_bb` th) >>
       mp_tac (Q.AP_TERM `\u:venom_state. u.vs_inst_idx` th)) >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `sf.cf_fn`, `i` |-> `i1:instruction`,
    `s` |-> `sr1:venom_state`, `t` |-> `tr1:venom_state`, `j` |-> `j1:instruction`]
     m2v_active_supply_cursor) >>
  impl_tac >- fs[Abbr `tr1`] >> strip_tac >>
  qexistsl_tac [`rest`, `sf.cf_params`, `DRESTRICT sf.cf_prov (COMPL (set sf.cf_inst.inst_outputs))`,
    `un`, `sf.cf_fn`, `i1`, `sr1`] >>
  BETA_TAC >> simp[] >>
  conj_tac
  >- (gen_tac >> Cases_on `MEM v sf.cf_inst.inst_outputs` >> simp[FLOOKUP_DRESTRICT]) >>
  conj_tac
  >- (conj_tac
      >- (simp[FLOOKUP_DRESTRICT, AllCaseEqs()] >> metis_tac[MEM]) >>
      metis_tac[MEM]) >>
  disj1_tac >> fs[Abbr `un`] >> metis_tac[]
QED

(* Before the n-th reading. *)
Theorem m2v_pull_return_upto:
  ^(m2v_pull_cut_row 4)
Proof
  cheat
QED

(* The block relation at one frame, the block-start relation and the
   returned one, as the block statement's Rs, Rb and Rr.  Its Rf is
   trivial: the events ask only that the target halts too. *)
val m2v_Rs = ``\fn stk stk' (PG:(num # num) option list) (s:venom_state) (t:venom_state).
  ?G tn tg i. ^m2v_pair vs C D stk stk' PG G tn tg fn i s t``
val m2v_Rb = ``\fn stk stk' (PG:(num # num) option list) (s:venom_state) (t:venom_state).
  t.vs_current_bb = s.vs_current_bb /\
  (^gen_block_pair_g) ^m2v_Tf (^m2v_pair vs C D) stk stk' PG fn s t``
val m2v_Rr = ``\fn stk stk' (PG:(num # num) option list) ret (s:venom_state) (t:venom_state).
  (^gen_return_pair_g) (^m2v_pair vs C D) stk stk' PG fn ret s t``

(* The instruction pairing: the rewrite up to its fresh ID, and the
   instruction itself where nothing is promoted, so a GAS keeps its site. *)
val m2v_paired = ``\fn (i:instruction) (j:instruction).
  j with inst_id := (^m2v_Ti fn i).inst_id = ^m2v_Ti fn i /\
  (^m2v_Ti fn i = i ==> j = i)``

fun m2v_ends rs src tgt = ``
  case ^src of
    OK u => (extra:(string # num) list) = [] /\ ?v. ^tgt = OK v /\ ^rs u v
  | Halt u => extra = [] /\ ?v. ^tgt = Halt v
  | IntRet a u => extra = [] /\ ?v. ^tgt = IntRet a v /\ ^m2v_Rr fn stk stk' PG a u v
  | _ => T``

(* The stage's strong induction at this fuel: the callees' events. *)
val m2v_callee_events = ``
  !fn stk stk' PG s t.
    MEM fn C.ctx_functions /\ ^m2v_Rb fn stk stk' PG s t ==>
    ?extra.
      gas_events_blocks fuel C' (^m2v_Tf fn) t = gas_events_blocks fuel C fn s ++ extra /\
      case run_blocks fuel C fn s of
        Halt u => (extra:(string # num) list) = [] /\ ?v. run_blocks fuel C' (^m2v_Tf fn) t = Halt v
      | IntRet a u => extra = [] /\
          ?v. run_blocks fuel C' (^m2v_Tf fn) t = IntRet a v /\ ^m2v_Rr fn stk stk' PG a u v
      | _ => T``

(* The entry clause: dse_round_context_lift_gen's entry hypothesis. *)
Theorem m2v_entry_clause:
  ^(m2v_close_mode (bnorm ``^(m2v_hyps_at m2v_mode) ==>
    !name fn lbl.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl ==>
      (^gen_block_pair_g) ^m2v_Tf (^(m2v_pair_at m2v_mode) vs C D) [] [] [] fn
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)
        (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>)``))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `first_block_no_phi fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  mp_tac m2v_supply_entry_blocks >> impl_tac >- simp[] >> strip_tac >>
  rpt gen_tac >> strip_tac >>
  qmatch_asmsub_abbrev_tac `enters_block fn root s1` >>
  `enters_block fn root root /\ s1 = root` by
    (qpat_x_assum `enters_block fn root s1` mp_tac >>
     simp[enters_block_def, Abbr `root`, eval_phis_no_phis, no_phis_phi_prefix_length_zero]) >>
  `enters_block (^(bnorm ``^m2v_Tf fn``)) root root` by
    simp[enters_block_def, Abbr `root`, eval_phis_no_phis, no_phis_phi_prefix_length_zero] >>
  qexistsl_tac [`root`, `FEMPTY`, `entry_taint`, `entry_taint`] >>
  `frame_reachable_while b (\G tn fn i s. ~decode_stop G tn fn s)
      vs C [] [] FEMPTY entry_taint fn inst root` by
    (irule frame_reachable_while_entry >> (bossLib.gvs [])) >>
  `root.vs_vars = FEMPTY` by fs[Abbr `root`, o1_initial_state_ok_def] >>
  `root with vs_vars := FEMPTY = root` by simp[venom_state_component_equality] >>
  qpat_x_assum `s1 = root` SUBST_ALL_TAC >>
  `taint_agree (ctx_has_dalloca C) D (^(bnorm ``^m2v_promoted_bytes fn root []``))
       entry_taint root (root with vs_vars := DRESTRICT root.vs_vars (COMPL (m2v_fresh_vars fn)))` by
    simp[DRESTRICT_FEMPTY, taint_agree_def, o1LowerDloadSharedTheory.ld_shared_agree_refl] >>
  gvs[Abbr `root`, o1_initial_state_ok_def,
      allocas_non_overlapping_empty, m2v_entry_promoted_unbound,
      taint_agree_def, o1LowerDloadSharedTheory.ld_shared_agree_refl,
      DRESTRICT_FEMPTY, entry_taint_def, lookup_var_def, op_taint_def,
      venom_state_component_equality]
QED

val m2v_entry_clause = m2v_at_false m2v_entry_clause

(* The stage discharges this premise using m2v_prefix_call_entry_mode. *)
val m2v_invoke_entry_premise = m2v_invoke_entry_at m2v_mode

Triviality m2v_invoke_resume_step:
  ^(bnorm ``^(m2v_hyps_at m2v_mode) /\
    tf.cf_inst = sf.cf_inst /\ sf.cf_inst.inst_opcode = INVOKE /\
    ALL_DISTINCT (fn_labels sf.cf_fn) /\
    (^gen_return_pair_g) (^(m2v_pair_at m2v_mode) vs C D)
      (sf::stk) (tf::stk') CP callee ret se te /\
    bind_outputs sf.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state sf.cf_state se)) = SOME u ==>
    ?tr. bind_outputs tf.cf_inst.inst_outputs ret.iret_values
           (adopt_return_fmp ret (merge_callee_state tf.cf_state te)) = SOME tr /\
         (^gen_step_result_g) ^m2v_Tf (^(m2v_pair_at m2v_mode) vs C D) ^m2v_TR
           stk stk' sf.cf_params sf.cf_fn sf.cf_inst sf.cf_state tf.cf_state (OK u) (OK tr)``)
Proof
  strip_tac >>
  rename1 `step_inst_base ri rs = IntRet ret se` >>
  rename1 `step_inst_base ri rt = IntRet ret te` >>
  `se = rs /\ te = rt` by gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  qpat_x_assum `se = rs` SUBST_ALL_TAC >>
  qpat_x_assum `te = rt` SUBST_ALL_TAC >>
  drule lowerDloadReturnBoundaryTheory.ld_bind_outputs_target_exists >>
  disch_then (qspec_then `adopt_return_fmp ret (merge_callee_state tf.cf_state rt)` strip_assume_tac) >>
  rename1 `bind_outputs _ _ (adopt_return_fmp ret (merge_callee_state tf.cf_state rt)) = SOME tr` >>
  `bind_outputs tf.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state tf.cf_state rt)) = SOME tr` by simp[] >>
  `step_inst 0 C ri rs = IntRet ret rs` by simp[step_inst_non_invoke] >>
  rename1 `frame_reachable_while b _ vs C (sf::stk) CP Gr tnr callee ri rs` >>
  qmatch_asmsub_rename_tac `taint_agree _ D _ tnr rs
    (rt with vs_vars := DRESTRICT rt.vs_vars (COMPL (m2v_fresh_vars callee)))` >>
  rename1 `tgr.t_stor SUBSET tnr.t_stor` >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`, `i` |-> `ri:instruction`,
    `s` |-> `rs:venom_state`, `t` |-> `rt:venom_state`, `PG` |-> `CP:(num # num) option list`,
    `tn` |-> `tnr:taint`, `tg` |-> `tgr:taint`, `G` |-> `Gr:string |-> num # num`,
    `rest` |-> `stk:call_frame list`, `mode` |-> `b`, `fuel` |-> `0`] m2v_resume_call_pair_mode) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `sr` (qx_choose_then `next` strip_assume_tac)) >>
  `sr = u` by fs[] >>
  qpat_x_assum `sr = u` SUBST_ALL_TAC >>
  qexists_tac `tr` >> simp[is_terminator_def] >>
  rpt gen_tac >> disch_tac >>
  rename1 `active_inst sf.cf_fn resumed (u with vs_inst_idx := SUC sf.cf_state.vs_inst_idx)` >>
  `resumed = next` by metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique] >>
  qpat_x_assum `resumed = next` SUBST_ALL_TAC >>
  qexistsl_tac [`DRESTRICT sf.cf_prov (COMPL (set sf.cf_inst.inst_outputs))`,
    `tnr with t_var := DRESTRICT sf.cf_tvar (COMPL (set sf.cf_inst.inst_outputs))`,
    `tgr with t_var := DRESTRICT tf.cf_tvar (COMPL (set tf.cf_inst.inst_outputs))`] >>
  fs[] >> rpt conj_tac >> (bossLib.gvs [])
QED

(* The INVOKE clause: callee entry, and the caller's step at the return. *)
Theorem m2v_invoke_clause:
  ^(m2v_close_mode ``^m2v_invoke_entry_premise ==> ^(m2v_obligation_at m2v_mode 6)``)
Proof
  rpt gen_tac >> disch_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!a b p g n m f i s t nm ops callee args cs. _ ==> lookup_function _ _ = _ /\ _`
    (drule_all_then strip_assume_tac) >>
  `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `wf_function callee` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  conj_tac >- simp[m2v_supply_keeps_other_opcodes] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qabbrev_tac `sf = <|cf_fn := fn; cf_inst := inst; cf_state := s; cf_params := PG;
        cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `tf = <|cf_fn := ^(bnorm ``^m2v_Tf fn``); cf_inst := inst; cf_state := t; cf_params := PG;
        cf_prov := DRESTRICT G (COMPL (m2v_fresh_vars fn)); cf_tvar := tg.t_var|>` >>
  qabbrev_tac `CP = MAP (op_prov G) ops` >>
  qexistsl_tac [`sf`, `tf`, `CP`, `ct`] >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt gen_tac >> strip_tac >>
      rename1 `active_inst callee entered s1` >>
      `s1 = cs` by gvs[enters_block_def] >>
      qpat_x_assum `s1 = cs` SUBST_ALL_TAC >>
      `ALL_DISTINCT (fn_labels callee)` by fs[wf_function_def] >>
      `entered = first` by metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique] >>
      qpat_x_assum `entered = first` SUBST_ALL_TAC >>
      qexistsl_tac [`ct`, `FEMPTY`, `callee_entry_taint b G tn callee inst`,
        `callee_entry_taint b tf.cf_prov tg (^(bnorm ``^m2v_Tf callee``)) inst`] >>
      asm_rewrite_tac[] >> simp_tac (srw_ss()) [Abbr `sf`, Abbr `tf`, Abbr `CP`] >>
      rpt conj_tac >> (bossLib.gvs [])) >>
  `ALL_DISTINCT (fn_labels fn)` by
    (qpat_assum `frame_reachable_while b _ vs C stk PG G tn fn inst s`
       (strip_assume_tac o MATCH_MP (SPEC_ALL frame_reachable_functions_member) o
        MATCH_MP (SPEC_ALL frame_reachable_while_unrestricted)) >>
     fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM, wf_function_def]) >>
  rpt gen_tac >>
  disch_then (CONJUNCTS_THEN2 assume_tac (CONJUNCTS_THEN2 kall_tac assume_tac)) >>
  mp_tac (Q.INST [`sf` |-> `sf`, `tf` |-> `tf`] m2v_invoke_resume_step) >>
  impl_tac >- (rpt conj_tac >> simp[Abbr `sf`, Abbr `tf`]) >>
  simp_tac (srw_ss()) [Abbr `sf`, Abbr `tf`]
QED

Theorem m2v_gas_invoke_row:
  ^(bnorm ``^m2v_hyps /\ ^m2v_callee_events /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\ ^m2v_paired fn i j /\
    ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
    i.inst_opcode = INVOKE ==>
    ?extra.
      gas_events_step fuel C' owner j t = gas_events_step fuel C owner i s ++ extra /\
      ^(m2v_ends ``\u v. ^m2v_Rs fn stk stk' PG
            (u with vs_inst_idx := SUC s.vs_inst_idx)
            (v with vs_inst_idx := SUC t.vs_inst_idx)``
          ``step_inst fuel C i s`` ``step_inst fuel C' j t``)``)
Proof
  strip_tac >>
  `j = i` by fs[m2v_supply_keeps_other_opcodes] >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  Cases_on `decode_invoke i`
  >- (qexists_tac `gas_events_step fuel C' owner i t` >>
      simp[gasEventsTheory.gas_events_step_def, Once step_inst_def]) >>
  rename1 `decode_invoke i = SOME call` >> PairCases_on `call` >>
  Cases_on `lookup_function call0 C.ctx_functions`
  >- (qexists_tac `gas_events_step fuel C' owner i t` >>
      simp[gasEventsTheory.gas_events_step_def, Once step_inst_def]) >>
  Cases_on `eval_operands call1 s`
  >- (qexists_tac `gas_events_step fuel C' owner i t` >>
      simp[gasEventsTheory.gas_events_step_def, Once step_inst_def]) >>
  rename1 `lookup_function call0 C.ctx_functions = SOME callee` >>
  rename1 `eval_operands call1 s = SOME args` >>
  Cases_on `setup_callee callee args s`
  >- (qexists_tac `gas_events_step fuel C' owner i t` >>
      simp[gasEventsTheory.gas_events_step_def, Once step_inst_def]) >>
  rename1 `setup_callee callee args s = SOME cs` >>
  drule_all_then strip_assume_tac m2v_prefix_call_entry >>
  qabbrev_tac `callee' = ^(bnorm ``^m2v_Tf callee``)` >>
  qabbrev_tac `sf = <|cf_fn := fn; cf_inst := i; cf_state := s; cf_params := PG;
        cf_prov := G; cf_tvar := tn.t_var|>` >>
  qabbrev_tac `tf = <|cf_fn := ^(bnorm ``^m2v_Tf fn``); cf_inst := i; cf_state := t; cf_params := PG;
        cf_prov := DRESTRICT G (COMPL (m2v_fresh_vars fn)); cf_tvar := tg.t_var|>` >>
  qabbrev_tac `CP = MAP (op_prov G) call1` >>
  qpat_assum `!fn stk stk' PG s t. MEM fn C.ctx_functions /\ _ ==> _`
    (qspecl_then [`callee`, `sf::stk`, `tf::stk'`, `CP`, `cs`, `ct`] mp_tac) >>
  impl_tac
  >- (conj_tac >- metis_tac[lookup_function_MEM] >>
      conj_tac
      >- (qpat_assum `taint_agree _ D _ _ cs _`
              (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_current_bb` o MATCH_MP taint_agree_frame) >>
          simp[]) >>
      rpt strip_tac >>
      `s1 = cs` by gvs[enters_block_def] >>
      `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `ALL_DISTINCT (fn_labels callee)` by
        fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, wf_function_def, EVERY_MEM] >>
      `inst = first` by metis_tac[fmpStageBlockSimCodeTheory.active_inst_unique] >>
      qexistsl_tac [`ct`, `FEMPTY`, `tn with t_var := FEMPTY`, `tg with t_var := FEMPTY`] >>
      qpat_x_assum `s1 = cs` SUBST_ALL_TAC >> qpat_x_assum `inst = first` SUBST_ALL_TAC >>
      conj_tac >- fs[Abbr `callee'`] >> asm_rewrite_tac[]) >>
  strip_tac >>
  qexists_tac `extra` >>
  qpat_x_assum `C' = _` (fn ctx_eq =>
    simp[gasEventsTheory.gas_events_step_def, Once step_inst_def] >>
    Cases_on `run_blocks fuel C callee cs` >> gvs[] >> simp[Once step_inst_def] >>
    assume_tac ctx_eq) >>
  rename1 `run_blocks fuel C callee cs = IntRet ret se` >>
  rename1 `run_blocks fuel C' callee' ct = IntRet ret te` >>
  Cases_on `bind_outputs i.inst_outputs ret.iret_values
     (adopt_return_fmp ret (merge_callee_state s se))` >> simp[] >>
  `?tr. bind_outputs i.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state t te)) = SOME tr` by
    metis_tac[lowerDloadReturnBoundaryTheory.ld_bind_outputs_target_exists] >>
  pop_assum strip_assume_tac >>
  suspend "resume"
QED

Resume m2v_gas_invoke_row[resume]:
  rename1 `step_inst_base inst u = IntRet ret se` >>
  rename1 `step_inst_base inst v = IntRet ret te` >>
  `se = u /\ te = v` by gvs[step_inst_base_opcode_eqs, AllCaseEqs()] >>
  `step_inst fuel C inst u = IntRet ret u` by simp[step_inst_non_invoke] >>
  `bind_outputs tf.cf_inst.inst_outputs ret.iret_values
      (adopt_return_fmp ret (merge_callee_state tf.cf_state v)) = SOME tr` by
    gvs[Abbr `tf`, Abbr `sf`] >>
  mp_tac (Q.INST [`fn` |-> `callee:ir_function`, `i` |-> `inst:instruction`,
    `s` |-> `u:venom_state`, `t` |-> `v:venom_state`, `PG` |-> `CP:(num # num) option list`,
    `tn` |-> `tn':taint`, `tg` |-> `tg':taint`, `G` |-> `G':string |-> num # num`,
    `rest` |-> `stk:call_frame list`] m2v_resume_call_pair) >>
  impl_tac
  >- (simp[] >> rpt conj_tac
      >- (qexistsl_tac [`saved'`, `saved_tg'`] >> asm_rewrite_tac[]) >>
      first_assum ACCEPT_TAC) >>
  disch_then (qx_choose_then `sr` (qx_choose_then `next` strip_assume_tac)) >>
  simp[] >> fs[Abbr `sf`, Abbr `tf`] >>
  `sr = x` by metis_tac[optionTheory.SOME_11] >>
  qpat_x_assum `sr = x` SUBST_ALL_TAC >>
  qexistsl_tac [`DRESTRICT G (COMPL (set i.inst_outputs))`,
    `tn' with t_var := DRESTRICT tn.t_var (COMPL (set i.inst_outputs))`,
    `tg' with t_var := DRESTRICT tg.t_var (COMPL (set i.inst_outputs))`, `next`] >>
  fs[] >> rpt conj_tac >> first_assum ACCEPT_TAC
QED

Finalise m2v_gas_invoke_row

Theorem m2v_gas_rewrite_block_parts:
  ^(bnorm ``!xs x fn su.
    EVERY (\i. ~is_terminator i.inst_opcode) xs /\ is_terminator x.inst_opcode ==>
    ?xs' ins.
      FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su (xs ++ [x])) =
        xs' ++ ins ++ [x] /\
      LIST_REL (^m2v_paired fn) xs xs' /\
      EVERY (\i. ~is_terminator i.inst_opcode) xs'``)
Proof
  Induct >> rpt gen_tac >> simp[] >> strip_tac
  >- (Cases_on `x.inst_opcode = RETURN`
      >- (qspecl_then [`fn`, `su`, `su`, `x`] strip_assume_tac m2v_rewrite_supply_cursor >>
          Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su x` >>
          gvs[m2v_rewrite_insts_supply_def] >> metis_tac[]) >>
      `~MEM x.inst_opcode [MLOAD; MSTORE; RETURN]` by
        (CCONTR_TAC >> fs[] >> gvs[is_terminator_def]) >>
      `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su x) = [x]` by
        (irule m2v_supply_keeps_other_opcodes >> fs[]) >>
      Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su x` >>
      gvs[m2v_rewrite_insts_supply_def] >> metis_tac[]) >>
  `h.inst_opcode <> RETURN` by (strip_tac >> gvs[is_terminator_def]) >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su1 (xs ++ [x])` >>
  qspecl_then [`fn`, `su`, `isup fn h`, `h`] strip_assume_tac m2v_rewrite_supply_cursor >>
  gvs[m2v_rewrite_insts_supply_def] >>
  first_x_assum (qspecl_then [`x`, `fn`, `su1`] strip_assume_tac) >>
  gvs[] >> qexistsl_tac [`j::xs'`, `ins`] >>
  simp[] >>
  mp_tac (Q.INST [`i` |-> `h:instruction`, `ps` |-> `m2v_promo_list fn`, `su` |-> `su`]
    m2v_control_rewrite_kept) >>
  simp[] >> Cases_on `MEM j.inst_opcode [ASSIGN; MSTORE]` >> fs[is_terminator_def]
QED

Theorem m2v_gas_block_shape:
  ^(bnorm ``^m2v_hyps /\ MEM fn C.ctx_functions /\ MEM bb fn.fn_blocks ==>
    ?xs x xs' ins x'.
      bb.bb_instructions = xs ++ [x] /\ is_terminator x.inst_opcode /\
      EVERY (\i. ~is_terminator i.inst_opcode) xs /\
      (^m2v_Tb fn bb).bb_instructions = xs' ++ ins ++ [x'] /\
      LIST_REL (^m2v_paired fn) xs xs' /\ EVERY (\i. ~is_terminator i.inst_opcode) xs'``)
Proof
  strip_tac >>
  `wf_function fn` by fs[o1_ctx_shape_at_def, o1_fn_shape_at_def, EVERY_MEM] >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `bb_well_formed bb` by metis_tac[wf_function_def] >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode` by
    fs[bb_well_formed_def] >>
  `bb.bb_instructions = FRONT bb.bb_instructions ++ [LAST bb.bb_instructions]` by
    metis_tac[APPEND_FRONT_LAST] >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac) m2v_lookup_supply_block >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup (fn:ir_function)) fn.fn_blocks` >>
  gvs[m2v_transform_function_supply_raw_def] >>
  drule_then assume_tac wf_block_front_nonterm >>
  qspecl_then [`FRONT bb.bb_instructions`, `LAST bb.bb_instructions`, `fn`, `sb`]
    mp_tac m2v_gas_rewrite_block_parts >> simp[] >> strip_tac >>
  qexistsl_tac [`FRONT bb.bb_instructions`, `LAST bb.bb_instructions`, `xs'`, `ins`,
    `LAST bb.bb_instructions`] >>
  simp[] >> metis_tac[]
QED

Triviality m2v_supply_filter_blocks_opcode:
  !bbs su.
    ~MEM op [MLOAD; MSTORE; RETURN; ASSIGN] ==>
    FILTER (\j. j.inst_opcode = op)
      (fn_insts_blocks (FST (m2v_rewrite_blocks_supply promos su bbs))) =
    FILTER (\j. j.inst_opcode = op) (fn_insts_blocks bbs)
Proof
  Induct >> simp[m2v_rewrite_blocks_supply_def, fn_insts_blocks_def] >>
  rpt strip_tac >>
  Cases_on `m2v_rewrite_insts_supply promos su h.bb_instructions` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_blocks_supply promos su1 bbs` >>
  first_x_assum (qspec_then `su1` mp_tac) >>
  qspecl_then [`h.bb_instructions`, `su`] mp_tac m2v_supply_filter_insts_opcode >>
  simp[fn_insts_blocks_def, FILTER_APPEND_DISTRIB, AND_IMP_INTRO]
QED

Triviality m2v_supply_filter_fn_opcode:
  ^(bnorm ``~MEM op [MLOAD; MSTORE; RETURN; ASSIGN] ==>
    FILTER (\j. j.inst_opcode = op) (fn_insts (^m2v_Tf fn)) =
    FILTER (\j. j.inst_opcode = op) (fn_insts fn)``)
Proof
  strip_tac >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup (fn:ir_function)) fn.fn_blocks` >>
  qspecl_then [`fn.fn_blocks`, `fsup (fn:ir_function)`] mp_tac
    (Q.INST [`promos` |-> `m2v_promo_list fn`] m2v_supply_filter_blocks_opcode) >>
  simp[m2v_transform_function_supply_raw_def, fn_insts_def]
QED

Theorem m2v_supply_dload_count:
  ^(bnorm ``C' = C with ctx_functions := MAP ^m2v_Tf C.ctx_functions ==>
    lowerDloadDefs$ctx_dload_count C' = lowerDloadDefs$ctx_dload_count C``)
Proof
  simp[lowerDloadDefsTheory.ctx_dload_count_def, MAP_MAP_o, combinTheory.o_DEF,
       m2v_supply_filter_fn_opcode]
QED

Theorem m2v_supply_has_dalloca:
  ^(bnorm ``C' = C with ctx_functions := MAP ^m2v_Tf C.ctx_functions ==>
    (ctx_has_dalloca C' <=> ctx_has_dalloca C)``)
Proof
  `!xs. EXISTS (\i. i.inst_opcode = DALLOCA) xs <=>
        FILTER (\i. i.inst_opcode = DALLOCA) xs <> []` by
    simp[EXISTS_MEM, FILTER_NEQ_NIL] >>
  simp[ctx_has_dalloca_def, EXISTS_MAP, m2v_supply_filter_fn_opcode]
QED

Triviality m2v_supply_no_return_map:
  ^(bnorm ``!xs su. EVERY (\i. i.inst_opcode <> RETURN) xs ==>
    FST (m2v_rewrite_insts_supply (m2v_promo_list fn) su xs) =
    MAP (^m2v_Ti fn) xs``)
Proof
  Induct >- simp[m2v_rewrite_insts_supply_def] >> simp[] >> rpt strip_tac >>
  Cases_on `m2v_rewrite_inst_supply (m2v_promo_list fn) su h` >>
  rename1 `_ = (out,su1)` >>
  Cases_on `m2v_rewrite_insts_supply (m2v_promo_list fn) su1 xs` >>
  qspecl_then [`fn`, `su`, `isup fn h`, `h`] strip_assume_tac m2v_rewrite_supply_cursor >>
  first_x_assum (qspec_then `su1` mp_tac) >>
  gvs[m2v_rewrite_insts_supply_def]
QED

Triviality m2v_supply_step_back_assign:
  ^(bnorm ``(!v. oper = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    step_back_assign i oper = SOME result ==>
    step_back_assign (^m2v_Ti fn i) oper = SOME result``)
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> drule FIND_MEM >> strip_tac >>
  rename1 `MEM (ao,pvar,sz) (m2v_promo_list fn)` >>
  `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def]) >>
  Cases_on `oper` >> gvs[step_back_assign_def, AllCaseEqs()] >> metis_tac[]
QED

Triviality m2v_supply_same_after_assigns:
  ^(bnorm ``!xs a b.
    EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn) xs /\
    (!v. a = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. b = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    same_after_assigns xs a b ==> same_after_assigns (MAP (^m2v_Ti fn) xs) a b``)
Proof
  Induct >> simp[same_after_assigns_def] >> rpt gen_tac >>
  Cases_on `a = b` >> simp[] >>
  Cases_on `step_back_assign h a` >> Cases_on `step_back_assign h b` >> simp[] >>
  strip_tac >>
  `!input output. (!v. input = Var v ==> v NOTIN m2v_fresh_vars fn) /\
      step_back_assign h input = SOME output ==>
      !v. output = Var v ==> v NOTIN m2v_fresh_vars fn` by
    (rpt strip_tac >> metis_tac[SRULE [IN_COMPL]
      (Q.INST [`P` |-> `COMPL (m2v_fresh_vars fn)`]
        contextCodegenRelPropsTheory.step_back_assign_preserves_vars)]) >>
  imp_res_tac m2v_supply_step_back_assign >> gvs[] >>
  first_x_assum irule >> metis_tac[]
QED

Theorem m2v_supply_revert_pair:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb k l ==>
    ?bb'. lookup_block lbl (^m2v_Tf fn).fn_blocks = SOME bb' /\
          revert_forward_pair bb' k l``)
Proof
  strip_tac >>
  drule_then strip_assume_tac lowerDloadConfiguredOriginsTheory.revert_forward_pair_split >>
  `bb_well_formed bb` by metis_tac[lookup_block_MEM, wf_function_def] >>
  `EL l bb.bb_instructions = b /\ l < LENGTH bb.bb_instructions` by
    gvs[EL_APPEND, arithmeticTheory.ADD1] >>
  qpat_assum `bb_well_formed bb`
    (assume_tac o cj 3 o REWRITE_RULE [bb_well_formed_def]) >>
  `l = PRE (LENGTH bb.bb_instructions)` by
    (qpat_assum `!i. i < LENGTH bb.bb_instructions /\ _ ==> _`
       (qspec_then `l` mp_tac) >> asm_simp_tac bool_ss [is_terminator_def]) >>
  `post = []` by
    (qpat_assum `l = PRE _` mp_tac >>
     qpat_assum `l = LENGTH pre + _` (PURE_REWRITE_TAC o single) >>
     qpat_assum `bb.bb_instructions = _` (PURE_REWRITE_TAC o single) >>
     Cases_on `post` >> simp_tac (srw_ss()) [] >> decide_tac) >>
  `EVERY (\i. i.inst_opcode <> RETURN) bb.bb_instructions` by
    (simp_tac bool_ss [EVERY_EL] >> rpt gen_tac >> strip_tac >> CCONTR_TAC >>
     `((EL n bb.bb_instructions).inst_opcode = RETURN)` by metis_tac[] >>
     `n = PRE (LENGTH bb.bb_instructions)` by
       (qpat_assum `!i. i < LENGTH bb.bb_instructions /\ _ ==> _`
          (qspec_then `n` mp_tac) >> asm_simp_tac bool_ss [is_terminator_def]) >>
     `n = l` by decide_tac >>
     `b.inst_opcode = RETURN` by metis_tac[] >>
     qpat_assum `b.inst_opcode = RETURN` mp_tac >>
     qpat_assum `b.inst_opcode = REVERT` (PURE_REWRITE_TAC o single) >>
     simp_tac (srw_ss()) []) >>
  qpat_x_assum `!i. i < LENGTH bb.bb_instructions /\ _ ==> _` kall_tac >>
  qpat_x_assum `l = PRE _` kall_tac >>
  qpat_x_assum `EL l bb.bb_instructions = b` kall_tac >>
  `!i v. MEM i bb.bb_instructions /\ MEM (Var v) i.inst_operands ==>
        v NOTIN m2v_fresh_vars fn` by
    (rpt strip_tac >>
     `MEM i (fn_insts fn)` by
       (simp[fn_insts_def] >> irule mem_fn_insts_blocks >>
        qexists_tac `bb` >> metis_tac[lookup_block_MEM]) >>
     fs[m2v_fresh_names_disjoint_def] >> metis_tac[]) >>
  qpat_assum `bb.bb_instructions = _` (fn eq =>
    qpat_x_assum `!i v. MEM i bb.bb_instructions /\ _ ==> _`
      (assume_tac o SIMP_RULE (srw_ss()) [eq, MEM_APPEND])) >>
  `EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn)
          (REVERSE pre) /\
    EVERY (\i. !v. MEM (Var v) i.inst_operands ==> v NOTIN m2v_fresh_vars fn)
          (REVERSE mid)` by
    (simp[EVERY_REVERSE, EVERY_MEM] >> metis_tac[]) >>
  `(!v. p = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. src = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. rds = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. p' = Var v ==> v NOTIN m2v_fresh_vars fn) /\
    (!v. rds' = Var v ==> v NOTIN m2v_fresh_vars fn)` by (fs[] >> metis_tac[]) >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac) m2v_lookup_supply_block >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup (fn:ir_function)) fn.fn_blocks` >>
  gvs[m2v_transform_function_supply_raw_def] >>
  `^(bnorm ``MAP (^m2v_Ti fn) mid``) = mid` by
    (GEN_REWRITE_TAC RAND_CONV empty_rewrites [GSYM MAP_ID] >>
     irule MAP_CONG >> simp[EVERY_MEM] >> rpt strip_tac >>
     `x.inst_opcode = ASSIGN` by
       (qpat_assum `EVERY (\i. i.inst_opcode = ASSIGN) mid`
          (mp_tac o BETA_RULE o Q.SPEC `x` o REWRITE_RULE [EVERY_MEM]) >> asm_rewrite_tac[]) >>
     simp[m2v_supply_keeps_other_opcodes]) >>
  `FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions) =
    ^(bnorm ``MAP (^m2v_Ti fn) pre``) ++ a::mid ++ [b]` by
    (qspecl_then [`bb.bb_instructions`, `sb`] mp_tac m2v_supply_no_return_map >>
     fs[MAP_APPEND, m2v_supply_keeps_other_opcodes, EVERY_APPEND]) >>
  qpat_assum `bb.bb_instructions = _` (fn eq =>
    qpat_assum `FST (m2v_rewrite_insts_supply _ sb bb.bb_instructions) = _`
      (PURE_REWRITE_TAC o single o REWRITE_RULE [eq])) >>
  `!oper. (!v. oper = Var v ==> v NOTIN m2v_fresh_vars fn) ==>
          !v. resolve_block_assigns (REVERSE mid) oper = Var v ==>
              v NOTIN m2v_fresh_vars fn` by
    (gen_tac >>
     qspecl_then [`REVERSE mid`, `oper`, `COMPL (m2v_fresh_vars fn)`] mp_tac
       contextCodegenRelPropsTheory.resolve_block_assigns_preserves_vars >>
     simp[EVERY_REVERSE]) >>
  mp_tac (Q.INST [`bb` |-> `bb with bb_instructions := ^(bnorm ``MAP (^m2v_Ti fn) pre``) ++ a::mid ++ [b]`,
    `pre` |-> `^(bnorm ``MAP (^m2v_Ti fn) pre``)`, `post` |-> `[]:instruction list`]
    lowerDloadConfiguredOriginsTheory.revert_forward_pair_segment) >>
  simp[GSYM MAP_REVERSE] >>
  impl_tac
  >- (rpt conj_tac >> irule m2v_supply_same_after_assigns >> simp[] >>
      rename1 `resolve_block_assigns (REVERSE mid) oper = Var _` >>
      qpat_assum `!oper. _ ==> !v. resolve_block_assigns (REVERSE mid) oper = _ ==> _`
        (qspec_then `oper` mp_tac) >> fs[] >> metis_tac[]) >>
  simp[]
QED

Theorem m2v_supply_revert_forward:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    s.vs_current_bb = t.vs_current_bb /\ s.vs_inst_idx = t.vs_inst_idx /\
    in_revert_forward fn s ==> in_revert_forward (^m2v_Tf fn) t``)
Proof
  simp[in_revert_forward_def, revert_forward_at_def] >>
  metis_tac[m2v_supply_revert_pair]
QED

Theorem m2v_row9_reachable_fn:
  fn_inst_wf fn /\ o2_fn_row_djmp_inv 9 fn ==> reachable_fn fn = fn
Proof
  simp[o2_fn_row_djmp_inv_def, o2_fn_row_def] >> strip_tac >>
  irule walk_reachable_from_insts >> simp[] >> rpt strip_tac >>
  simp[unitShapeDefsTheory.reachable_inst_def] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `phi_well_formed i.inst_operands` by gvs[inst_wf_def] >>
  `filter_phi_ops (reachable_preds fn b.bb_label) i.inst_operands =
   i.inst_operands` suffices_by simp[] >>
  irule simplifyCfgRepairDataflowTheory.filter_phi_ops_all_preds >>
  simp[] >> rpt strip_tac >>
  `fn_cfg_edge fn p b.bb_label` by metis_tac[] >>
  qpat_assum `fn_cfg_edge fn p b.bb_label`
    (strip_assume_tac o REWRITE_RULE [fn_cfg_edge_def]) >>
  simp[unitShapeDefsTheory.reachable_preds_def, MEM_FILTER, MEM_MAP] >>
  conj_tac >- (fs[cfgWfTheory.all_reachable_def] >> metis_tac[]) >>
  qexists_tac `bb` >> simp[]
QED

Triviality m2v_taint_alloc_fields:
  ^(bnorm ``^m2v_taint_rel dyn D X tn fn s t ==>
    t.vs_allocas = s.vs_allocas /\ t.vs_alloca_next = s.vs_alloca_next /\
    t.vs_fmp = s.vs_fmp /\ t.vs_initial_fmp = s.vs_initial_fmp``)
Proof
  disch_then (mp_tac o MATCH_MP taint_agree_frame) >>
  simp[venom_state_component_equality]
QED

Triviality m2v_inserted_store_alloc_fields:
  ^(bnorm ``i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i /\
    step_inst_base (^m2v_Ti fn i) t = OK te ==>
    te.vs_allocas = t.vs_allocas /\ te.vs_alloca_next = t.vs_alloca_next /\
    te.vs_fmp = t.vs_fmp /\ te.vs_initial_fmp = t.vs_initial_fmp``)
Proof
  strip_tac >>
  qspecl_then [`fn`, `isup fn i`, `isup fn i`, `i`]
    strip_assume_tac m2v_rewrite_supply_cursor >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, AllCaseEqs(), mstore_def]
QED

Theorem m2v_pull_alloc_bound:
  ^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    alloc_bound_ok s t``)
Proof
  strip_tac >> imp_res_tac m2v_taint_alloc_fields >>
  imp_res_tac m2v_inserted_store_alloc_fields >>
  fs[alloc_bound_ok_def, allocas_from_def, allocas_below_fmp_def] >>
  strip_tac >> first_assum ACCEPT_TAC
QED

Theorem m2v_pull_revert_boundary_shape:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    active_inst fn i s /\ in_revert_forward fn s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    (j.inst_opcode = RETURNDATACOPY \/ j.inst_opcode = REVERT) /\
    in_revert_forward fn' t``)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  `revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
  qspecl_then [`bb`, `s.vs_inst_idx`, `i`] mp_tac
    memSafeRunTheory.revert_forward_at_opcode >>
  asm_rewrite_tac[] >> strip_tac >>
  gvs[m2v_supply_keeps_other_opcodes] >>
  (conj_tac
   >- (qpat_assum `(j with inst_id := _) = i`
       (mp_tac o Q.AP_TERM `\x:instruction. x.inst_opcode`) >> simp[]) >>
  mp_tac (Q.INST [`fn` |-> `fn:ir_function`, `s` |-> `s:venom_state`]
    m2v_supply_revert_forward) >>
  qpat_assum `taint_agree _ _ _ _ s _` (fn th =>
    let val eq = MATCH_MP taint_agree_frame th in
      MAP_EVERY (mp_tac o (fn f => AP_TERM f eq))
        [``venom_state_vs_current_bb``, ``venom_state_vs_inst_idx``]
    end) >> simp[])
QED

Theorem m2v_pull_revert_boundary_access:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    active_inst fn i s /\ in_revert_forward fn s ==>
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    access_ok lo G' fn' j t``)
Proof
  strip_tac >>
  disch_then (fn pair => mp_tac (MATCH_MP m2v_pull_revert_boundary_shape (LIST_CONJ [
    ASSUME ``wf_function fn``, ASSUME ``m2v_fresh_names_disjoint fn``,
    ASSUME ``active_inst fn i s``, ASSUME ``in_revert_forward fn s``, pair]))) >>
  strip_tac >> simp[access_ok_def]
QED

Triviality m2v_pull_assign_opcode:
  ^(bnorm ``i.inst_opcode = ASSIGN /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    j.inst_opcode = ASSIGN``)
Proof
  strip_tac >> gvs[m2v_supply_keeps_other_opcodes] >>
  qpat_assum `(j with inst_id := _) = i`
    (mp_tac o Q.AP_TERM `\x:instruction. x.inst_opcode`) >> simp[]
QED

Theorem m2v_pull_assign_ptr_state:
  ^(bnorm ``i.inst_opcode = ASSIGN /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    ptr_state_ok lo G' tg fn' j t``)
Proof
  disch_then (mp_tac o MATCH_MP m2v_pull_assign_opcode) >>
  simp[ptr_state_ok_def, lowerDloadPtrTerminalTheory.dload_terminal_assign_access,
       lowerDloadPtrTerminalTheory.dload_terminal_assign_taint]
QED

Theorem m2v_pull_assign_boundary_mem:
  ^(bnorm ``^m2v_hyps /\ i.inst_opcode = ASSIGN ==>
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
    dload_offset_ok C' fn' j t /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)``)
Proof
  strip_tac >>
  disch_then (fn pair => (
    assume_tac (MATCH_MP m2v_pull_alloc_bound pair) >>
    assume_tac (MATCH_MP m2v_pull_assign_opcode
      (CONJ (ASSUME ``i.inst_opcode = ASSIGN``) pair)))) >>
  qpat_x_assum `alloc_bound_ok s t` (strip_assume_tac o REWRITE_RULE [alloc_bound_ok_def]) >>
  drule m2v_supply_dload_count >> strip_tac >>
  drule m2v_supply_has_dalloca >> strip_tac >>
  (conj_tac
   >- simp[raw_mem_ok_def, dalloca_no_wrap_def, inst_mem_ok_in_fn_def,
           inst_mem_below_frontiers_def, source_memory_read_ranges_def,
           source_memory_write_ranges_def] >>
   conj_tac >- simp[lowerDloadDefsTheory.dload_offset_ok_def] >>
   strip_tac >> irule o2RunAssignElimCarryTheory.dload_headroom_transport >>
   qexistsl_tac [`C`, `fn`, `i`, `s`] >> simp[])
QED

Theorem m2v_pull_revert_operand_taint:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    active_inst fn i s /\ i.inst_opcode = REVERT /\ taint_ok fn tn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    !oper. MEM oper j.inst_operands ==> op_taint tg oper = {}``)
Proof
  strip_tac >> gvs[m2v_supply_keeps_other_opcodes] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `j.inst_operands = i.inst_operands` by
    (qpat_assum `(j with inst_id := _) = _`
       (mp_tac o Q.AP_TERM `\x:instruction. x.inst_operands`) >>
     simp[m2v_supply_keeps_other_opcodes]) >>
  gen_tac >> strip_tac >>
  qpat_assum `j.inst_operands = i.inst_operands` (fn eq =>
    qpat_x_assum `MEM oper j.inst_operands` (assume_tac o REWRITE_RULE [eq])) >>
  `op_taint tn oper = {}` by
    (qpat_assum `taint_ok fn tn i s`
       (mp_tac o Q.SPEC `oper` o cj 1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
  namedCases_on `oper` ["literal", "v", "label"] >>
  simp[NoAsms, op_taint_def] >>
  `v NOTIN m2v_fresh_vars fn` by
    (qpat_assum `!v. MEM (Var v) i.inst_operands ==> _` (qspec_then `v` mp_tac) >> simp[]) >>
  qpat_assum `!v. v NOTIN m2v_fresh_vars fn ==> op_taint tg (Var v) SUBSET _`
    (qspec_then `v` mp_tac) >>
  qpat_assum `op_taint tn (Var v) = {}` (fn eq => simp[NoAsms, eq, op_taint_def,
    ASSUME ``v NOTIN m2v_fresh_vars fn``])
QED

Theorem m2v_pull_revert_boundary_mem:
  ^(bnorm ``^m2v_hyps /\ wf_function fn /\ m2v_fresh_names_disjoint fn /\
    active_inst fn i s /\ in_revert_forward fn s ==>
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
    dload_offset_ok C' fn' j t /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)``)
Proof
  strip_tac >> disch_then assume_tac >>
  `alloc_bound_ok s t` by (mp_tac m2v_pull_alloc_bound >> asm_rewrite_tac[]) >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t``)`
    (fn pair => mp_tac (MP m2v_pull_revert_boundary_shape (LIST_CONJ [
      ASSUME ``wf_function fn``, ASSUME ``m2v_fresh_names_disjoint fn``,
      ASSUME ``active_inst fn i s``, ASSUME ``in_revert_forward fn s``, pair]))) >>
  strip_tac >>
  qpat_x_assum `alloc_bound_ok s t` (strip_assume_tac o REWRITE_RULE [alloc_bound_ok_def]) >>
  drule m2v_supply_dload_count >> strip_tac >>
  drule m2v_supply_has_dalloca >> strip_tac >>
  (conj_tac
   >- (simp[raw_mem_ok_def, dalloca_no_wrap_def,
           inst_mem_ok_in_fn_def, GSYM in_revert_forward_def] >> decide_tac) >>
   conj_tac >- simp[lowerDloadDefsTheory.dload_offset_ok_def] >>
   strip_tac >>
   irule o2RunAssignElimCarryTheory.dload_headroom_transport >>
   qexistsl_tac [`C`, `fn`, `i`, `s`] >> simp[])
QED

Theorem m2v_decode_boundary_mem:
  ^(bnorm ``C' = C with ctx_functions := MAP ^m2v_Tf C.ctx_functions /\
    wf_function fn' /\ active_inst fn' j t /\ in_decode_abort_prefix fn' t /\
    alloc_bound_ok s t ==>
    (raw_mem_ok C fn i s ==> raw_mem_ok C' fn' j t) /\
    dload_offset_ok C' fn' j t /\
    (dload_headroom_ok C fn i s ==> dload_headroom_ok C' fn' j t)``)
Proof
  strip_tac >>
  drule m2v_supply_dload_count >> strip_tac >>
  drule m2v_supply_has_dalloca >> strip_tac >>
  irule o2RunAssignElimCarryTheory.decode_prefix_mem_carry >>
  simp[] >> rpt strip_tac >>
  irule venomExecPropsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def]
QED

Theorem pulls_back_plain_to_stopped:
  pulls_back_plain retaint vs vs' C C' B /\
  (!stk PG G tn fn i s stk' PG' G' tg fn' j t.
    B stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    alloc_bound_ok s t /\ (decode_stop G tn fn s ==> decode_stop G' tg fn' t)) ==>
  pulls_back retaint vs vs' C C' B
Proof
  simp[pulls_back_plain_def, pulls_back_def] >>
  strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum drule >> simp[pullback_at_def, pullback_or_stopped_def] >>
  strip_tac >> Cases_on `decode_stop G' tn' fn' s` >> metis_tac[]
QED

(* With a filter on the target's states.  The first hypothesis is
   pulls_back_plain_where written out: that definition sits above this theory
   (o2CutFilterScratch).  The second is asked only of the pairs it is used at. *)
Theorem pulls_back_plain_to_stopped_where:
  (!stk PG G tn fn i s.
     frame_reachable_while retaint (\G tn fn i s. ~decode_stop G tn fn s)
       vs' C' stk PG G tn fn i s /\ tgt_ok s ==>
     pullback_at retaint (\G tn fn i s. ~decode_stop G tn fn s) vs C
       (\stk PG G tn fn i s stk' PG' G' tn' fn' j t.
          B stk PG G tn fn i s stk' PG' G' tn' fn' j t /\ E s t)
       stk PG G tn fn i s) /\
  (!stk PG G tn fn i s stk' PG' G' tg fn' j t.
    B stk PG G tn fn i s stk' PG' G' tg fn' j t /\ E s t /\ tgt_ok t ==>
    alloc_bound_ok s t /\ (decode_stop G tn fn s ==> decode_stop G' tg fn' t)) ==>
  pulls_back_where tgt_ok E retaint vs vs' C C' B
Proof
  cheat
QED

Theorem m2v_stopped_pullback:
  ^(bnorm ``^m2v_hyps /\ pulls_back_plain F vs vs C C' (^m2v_pull vs C D) ==>
    pulls_back F vs vs C C' (^m2v_pull vs C D)``)
Proof
  strip_tac >> irule pulls_back_plain_to_stopped >> BETA_TAC >>
  (conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC]) >>
  rpt gen_tac >> disch_tac >>
  (conj_tac >- (mp_tac m2v_pull_alloc_bound >> asm_rewrite_tac[])) >>
  strip_tac >> mp_tac m2v_pull_decode_stop >> asm_rewrite_tac[]
QED

(* The rows assembled by the landed driver (frame_pullback_from_cases). *)
Theorem m2v_pullback:
  ^(bnorm ``^m2v_hyps ==>
    !stk' PG' G' tg fn' j t.
      frame_reachable_while F ^m2v_Q vs C' stk' PG' G' tg fn' j t ==>
      ^m2v_R stk' PG' G' tg fn' j t``)
Proof
  disch_then (fn hyps =>
    match_mp_tac frame_pullback_from_cases >>
    PURE_REWRITE_TAC [pullback_cases_def, pullback_return_case_def] >>
    BETA_TAC >>
    ACCEPT_TAC (LIST_CONJ (map (fn row => MP row hyps)
      [m2v_pull_entry, m2v_pull_step, m2v_pull_terminator,
       m2v_pull_invoke, m2v_pull_return])))
QED

(* m2v_stopped_pullback at m2v_pullback, before the n-th reading. *)
Theorem m2v_pulls_back_upto:
  ^(bnorm ``^m2v_cut_hyps ==>
    pulls_back_where (gas_cut n vs)
      (\(s:venom_state) (t:venom_state). s.vs_gas_readings = t.vs_gas_readings)
      F vs vs C C' (^m2v_pull vs C D)``)
Proof
  cheat
QED

(* Partition the projected request premise by the pullback witness. *)
fun m2v_pull_arm retaint k =
  let
    val (args, body) = strip_abs (m2v_pull_at retaint)
    val conjuncts = strip_conj body
    val shared = List.take (conjuncts, length conjuncts - 1)
    val arms = strip_disj (List.last conjuncts)
    val _ = if length arms = 3 then () else raise Fail "Mem2Var pullback arms moved"
  in
    list_mk_abs (args, list_mk_conj (shared @ [List.nth (arms, k)]))
  end

fun m2v_pull_request_arm_at retaint k = bnorm ``
  ^(m2v_hyps_at retaint) ==>
  !stk' PG' G' tg fn' j t te src_stk src_PG src_G src_tn src_fn src_i src_s.
    frame_reachable_while ^retaint ^m2v_Q vs C' stk' PG' G' tg fn' j t /\
    ~decode_stop G' tg fn' t /\ j.inst_opcode <> INVOKE /\
    step_inst_base j t = OK te /\ LENGTH t.vs_requests < LENGTH te.vs_requests /\
    frame_reachable_while ^retaint ^m2v_Q vs C src_stk src_PG src_G src_tn src_fn src_i src_s /\
    ^(m2v_pull_arm retaint k) vs C D src_stk src_PG src_G src_tn src_fn src_i src_s
      stk' PG' G' tg fn' j t ==>
    ?stk PG G tn fn i s se X X' tn'.
      frame_reachable ^retaint vs C stk PG G tn fn i s /\ active_inst fn i s /\
      i.inst_opcode <> INVOKE /\ step_inst_base i s = OK se /\
      taint_agree (ctx_has_dalloca C) D X tn s (^m2v_project fn t) /\
      taint_agree (ctx_has_dalloca C) D X' tn' se (^m2v_project fn te) /\
      tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans``

val m2v_pull_request_arm_statement = m2v_pull_request_arm_at boolSyntax.F

Triviality m2v_request_rewrite_kept:
  ^(bnorm ``(j with inst_id := (^m2v_Ti fn i).inst_id) = ^m2v_Ti fn i /\
    (j.inst_id <> (^m2v_Ti fn i).inst_id ==> i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i) /\
    step_inst_base j t = OK te /\ LENGTH t.vs_requests < LENGTH te.vs_requests ==>
    j = i /\ ^m2v_Ti fn i = i /\ MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]``)
Proof
  strip_tac >>
  `MEM j.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]` by
    (CCONTR_TAC >> fs[MEM] >>
     drule_all_then strip_assume_tac oracleExecPropsTheory.step_inst_base_oracle >> fs[]) >>
  `^(bnorm ``(^m2v_Ti fn i).inst_opcode = j.inst_opcode``)` by
    (qpat_assum `(j with inst_id := _) = _`
       (mp_tac o Q.AP_TERM `\u:instruction. u.inst_opcode`) >> simp[]) >>
  `^(bnorm ``MEM (^m2v_Ti fn i) (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i))``)` by
    (qspecl_then [`fn`, `isup fn i`, `isup fn i`, `i`] strip_assume_tac
       m2v_rewrite_supply_cursor >> simp[]) >>
  `~MEM j.inst_opcode [MLOAD; MSTORE; RETURN; ASSIGN]` by fs[MEM] >>
  mp_tac (Q.INST [`op` |-> `j.inst_opcode`, `promos` |-> `m2v_promo_list fn`,
                   `su` |-> `isup (fn:ir_function) i`, `i` |-> `i`] m2v_supply_filter_opcode) >>
  impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  `^(bnorm ``MEM (^m2v_Ti fn i) (FILTER (\u. u.inst_opcode = j.inst_opcode)
       (FST (m2v_rewrite_inst_supply (m2v_promo_list fn) (isup fn i) i)))``)` by simp[MEM_FILTER] >>
  qpat_x_assum `MEM _ (FILTER _ _)` mp_tac >>
  asm_rewrite_tac[] >> simp[MEM_FILTER] >> strip_tac >>
  `j.inst_id = i.inst_id` by (CCONTR_TAC >> fs[MEM]) >>
  qpat_x_assum `(j with inst_id := _) = _` mp_tac >>
  simp[instruction_component_equality]
  >> (bossLib.gvs [])
QED

Triviality m2v_request_reads_disjoint:
  ^(bnorm ``o1_ctx_shape_at ShapeO2 C /\ EVERY (o2_fn_row_djmp_inv 8) C.ctx_functions /\
    o1_initial_state_ok vs /\ src_inv_of b o2_ptr_ok D C vs /\
    EVERY m2v_promotable_wf C.ctx_functions /\ EVERY m2v_return_size_bounded C.ctx_functions /\
    EVERY m2v_promo_sizes_bounded C.ctx_functions /\
    frame_reachable b vs C stk PG G tn fn i s /\ active_inst fn i s /\
    ALL_DISTINCT (fn_labels fn) /\ MEM i.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] ==>
    !off len k. MEM (off,len) (source_memory_read_ranges i s) /\
      off <= k /\ k < off + len ==> k NOTIN ^m2v_promoted_bytes fn s stk``)
Proof
  strip_tac >> drule_then strip_assume_tac m2v_frame_reachable_to_false >>
  `src_inv_of F o2_ptr_ok D C vs` by (Cases_on `b` >> fs[] >> metis_tac[o2_src_inv_taint_drop]) >>
  `frame_reachable_while F ^m2v_Q vs C low PG G small fn i s /\ ~decode_stop G small fn s` by
    (irule frame_reachable_outside_decode_window >>
     fs[MEM, decodeAbortDefsTheory.pure_decode_opcode_def,
             decodeAbortDefsTheory.operand_only_opcode_def]) >>
  `~in_revert_forward fn s` by
    (irule active_inst_not_revert_forward >> simp[] >> qexists_tac `i` >> fs[MEM]) >>
  `~is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by fs[MEM, is_terminator_def] >>
  `FST (m2v_rewrite_inst_supply (m2v_promo_list fn) su i) = [i]` by
    (irule m2v_supply_keeps_other_opcodes >> fs[MEM]) >>
  rpt gen_tac >> strip_tac >>
  `^(bnorm ``k NOTIN ^m2v_promoted_bytes fn s low``)` by
    (qspecl_then [`vs`, `C`, `D`, `low`, `PG`, `G`, `small`, `fn`, `i`, `s`, `su`]
       mp_tac m2v_kept_access_disjoint >>
     impl_tac >- asm_rewrite_tac[] >>
     disch_then (qspecl_then [`off`, `len`, `k`] mp_tac) >> simp[]) >>
  qpat_x_assum `LIST_REL _ low stk` mp_tac >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  qpat_x_assum `k NOTIN _` mp_tac >>
  simp[EXISTS_MEM, MEM_EL, PULL_EXISTS, EVERY_EL] >>
  strip_tac >> gen_tac >> disch_tac >>
  rename1 `idx < LENGTH stk` >>
  qpat_assum `!n. n < LENGTH low ==> EL n stk = _` (qspec_then `idx` mp_tac) >>
  impl_tac >- fs[] >>
  disch_then (fn th => simp[Once th] >> simp[Once th]) >>
  first_x_assum (qspec_then `idx` mp_tac) >> simp[]
QED

Triviality m2v_external_step_back_from_visit:
  src_inv_of b o2_ptr_ok D C vs /\
  frame_reachable_while b ^m2v_Q vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ ALL_DISTINCT (fn_labels fn) /\ vs.vs_allocas = FEMPTY /\
  MEM inst.inst_opcode [CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2] /\
  taint_agree (ctx_has_dalloca C) D X tn s t /\ dse_reads_none X inst s /\
  terminates (step_inst_base inst s) /\ step_inst_base inst t = OK te ==>
  ?se. step_inst_base inst s = OK se /\
    taint_agree (ctx_has_dalloca C) D X (mode_step_taint b inst s se tn) se te
Proof
  strip_tac >>
  mp_tac (Q.INST [`r` |-> `step_inst_base inst s`] m2v_external_step_from_visit_mode) >>
  impl_tac >- asm_rewrite_tac[] >>
  Cases_on `step_inst_base inst s` >> fs[terminates_def]
QED

Theorem m2v_pull_request_ordinary:
  ^(m2v_close_mode (m2v_pull_request_arm_at m2v_mode 0))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_all_then strip_assume_tac m2v_request_rewrite_kept >>
  qpat_x_assum `j = src_i` SUBST_ALL_TAC >>
  qpat_assum `frame_reachable_while b _ vs C src_stk src_PG src_G src_tn src_fn src_i src_s`
    (assume_tac o MATCH_MP (SPEC_ALL frame_reachable_while_unrestricted)) >>
  `active_inst src_fn src_i src_s` by (fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM src_fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function src_fn /\ m2v_fresh_names_disjoint src_fn` by metis_tac[m2v_row8_source_facts] >>
  `ALL_DISTINCT (fn_labels src_fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `^(bnorm ``step_inst_base src_i (^m2v_project src_fn t) = OK (^m2v_project src_fn te)``)` by
    (irule m2v_kept_restrict_step >> asm_rewrite_tac[]) >>
  `terminates (step_inst_base src_i src_s)` by
    (irule m2v_external_source_progress_mode >> rpt conj_tac
     >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
     qexistsl_tac [`C`, `C'`, `D`, `src_G`, `src_PG`, `b`, `src_fn`, `fsup`, `isup`,
                   `src_stk`, `stk'`, `t`, `te`, `tg`, `src_tn`, `vs`] >>
     asm_rewrite_tac[]) >>
  qabbrev_tac `X = ^(bnorm ``^m2v_promoted_bytes src_fn src_s src_stk``)` >>
  `!off len k. MEM (off,len) (source_memory_read_ranges src_i src_s) /\
      off <= k /\ k < off + len ==> k NOTIN X` by
    (qunabbrev_tac `X` >>
     match_mp_tac (Q.INST [`C` |-> `C`, `D` |-> `D`, `vs` |-> `vs`, `b` |-> `b`,
        `G` |-> `src_G`, `PG` |-> `src_PG`, `tn` |-> `src_tn`] m2v_request_reads_disjoint) >>
     asm_rewrite_tac[]) >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `^(bnorm ``?se. step_inst_base src_i src_s = OK se /\
      taint_agree (ctx_has_dalloca C) D X (mode_step_taint b src_i src_s se src_tn)
        se (^m2v_project src_fn te)``)` by
    (irule m2v_external_step_back_from_visit >> rpt conj_tac >>
     (metisTools.METIS_TAC [])) >>
  pop_assum strip_assume_tac >>
  qexistsl_tac [`src_stk`, `src_PG`, `src_G`, `src_tn`, `src_fn`, `src_i`, `src_s`,
                `se`, `X`, `X`, `mode_step_taint b src_i src_s se src_tn`] >>
  asm_rewrite_tac[]
QED

Theorem m2v_pull_request_inserted_store:
  ^(m2v_close_mode (m2v_pull_request_arm_at m2v_mode 1))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `j = src_i` SUBST_ALL_TAC >>
  qpat_x_assum `step_inst_base src_i t = OK te` mp_tac >>
  simp[step_inst_base_opcode_eqs, AllCaseEqs()]
QED

val m2v_pull_request_ordinary = m2v_at_false m2v_pull_request_ordinary
val m2v_pull_request_inserted_store = m2v_at_false m2v_pull_request_inserted_store

Theorem m2v_pull_request_revert_forward:
  ^(m2v_pull_request_arm_statement 2)
Proof
  strip_tac >>
  MAP_EVERY Q.X_GEN_TAC [`stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `t`, `te`,
    `src_stk`, `src_PG`, `src_G`, `src_tn`, `src_fn`, `src_i`, `src_s`] >>
  strip_tac >>
  `MEM src_fn C.ctx_functions /\ active_inst src_fn src_i src_s` by
    metis_tac[frame_reachable_while_unrestricted,frame_reachable_functions_member,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  `ALL_DISTINCT (fn_labels src_fn)` by
    fs[o1_ctx_shape_at_def,o1_fn_shape_at_def,EVERY_MEM,wf_function_def] >>
  `get_instruction bb src_s.vs_inst_idx = SOME src_i` by
    metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup,optionTheory.SOME_11] >>
  `src_i.inst_opcode = ASSIGN \/ src_i.inst_opcode = REVERT` by
    (mp_tac (Q.SPECL [`bb`,`i0`,`j0`,`src_s.vs_inst_idx`,`src_i`]
       lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode) >>
     `i0 <= src_s.vs_inst_idx` by decide_tac >> simp[] >> metis_tac[]) >>
  `^(bnorm ``^m2v_Ti src_fn src_i``) = src_i` by fs[m2v_supply_keeps_other_opcodes] >>
  `j.inst_opcode = ASSIGN \/ j.inst_opcode = REVERT` by
    (qpat_assum `(j with inst_id := _) = _`
       (mp_tac o AP_TERM ``\u:instruction. u.inst_opcode``) >> fs[]) >>
  `step_inst 0 C' j t = OK te` by simp[step_inst_non_invoke] >>
  drule_all lowerDloadRequestObservationTheory.ld_request_growth_external >> fs[MEM]
QED

Theorem m2v_pull_request_premise:
  ^(bnorm ``^m2v_hyps ==>
    !stk' PG' G' tg fn' j t te.
      frame_reachable_while F ^m2v_Q vs C' stk' PG' G' tg fn' j t /\
      ~decode_stop G' tg fn' t /\ j.inst_opcode <> INVOKE /\
      step_inst_base j t = OK te /\ LENGTH t.vs_requests < LENGTH te.vs_requests ==>
      ?stk PG G tn fn i s se X X' tn'.
        frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
        i.inst_opcode <> INVOKE /\ step_inst_base i s = OK se /\
        taint_agree (ctx_has_dalloca C) D X tn s (^m2v_project fn t) /\
        taint_agree (ctx_has_dalloca C) D X' tn' se (^m2v_project fn te) /\
        tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans``)
Proof
  disch_then (fn hyps => MAP_EVERY (fn th => assume_tac (MP th hyps))
    [m2v_pullback, m2v_pull_request_ordinary, m2v_pull_request_inserted_store,
     m2v_pull_request_revert_forward]) >>
  MAP_EVERY Q.X_GEN_TAC [`stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `t`, `te`] >>
  strip_tac >>
  qpat_x_assum `!sp pp gp tp fp ip xp. _ ==> pullback_at _ _ _ _ _ sp pp gp tp fp ip xp`
    (drule_then mp_tac) >>
  PURE_REWRITE_TAC[pullback_at_def] >> BETA_TAC >>
  disch_then (List.foldr (fn (v, next) => qx_choose_then v next)
    (CONJUNCTS_THEN2 assume_tac mp_tac)
    [`src_stk`, `src_PG`, `src_G`, `src_tn`, `src_fn`, `src_i`, `src_s`]) >>
  disch_then (fn th =>
    let val parts = CONJUNCTS th in
      MAP_EVERY assume_tac (List.take (parts, length parts - 1)) >>
      let val keep = MAP_EVERY assume_tac o CONJUNCTS in
        DISJ_CASES_THEN2 keep (DISJ_CASES_THEN keep) (List.last parts)
      end
    end)
  >| (let
    fun finish k =
      qpat_assum `^(snd (dest_imp (m2v_pull_request_arm_statement k)))`
        (qspecl_then [`stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `t`, `te`,
                      `src_stk`, `src_PG`, `src_G`, `src_tn`, `src_fn`, `src_i`, `src_s`] mp_tac) >>
      impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >>
      disch_then ACCEPT_TAC
  in
    [finish 0, finish 1, finish 2]
  end)
QED

(* Before the n-th reading.  taint_agree gives the equal readings. *)
Theorem m2v_pull_request_premise_upto:
  ^(bnorm ``^m2v_cut_hyps ==>
    !stk' PG' G' tg fn' j t te.
      frame_reachable_while F ^m2v_Q vs C' stk' PG' G' tg fn' j t /\
      gas_cut n vs t /\ ~decode_stop G' tg fn' t /\ j.inst_opcode <> INVOKE /\
      step_inst_base j t = OK te /\ LENGTH t.vs_requests < LENGTH te.vs_requests ==>
      ?stk PG G tn fn i s se X X' tn'.
        frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
        i.inst_opcode <> INVOKE /\ step_inst_base i s = OK se /\
        taint_agree (ctx_has_dalloca C) D X tn s (^m2v_project fn t) /\
        taint_agree (ctx_has_dalloca C) D X' tn' se (^m2v_project fn te) /\
        tg.t_stor SUBSET tn.t_stor /\ tg.t_trans SUBSET tn.t_trans``)
Proof
  cheat
QED

(* Before the n-th reading.  The last clause is what the taint transport reads
   at the cut; nothing else here ties the readings of the two halts. *)
Theorem m2v_pull_halt_premise_upto:
  ^(bnorm ``^m2v_cut_hyps ==>
    !stk' PG' G' tg fn' j t te.
      frame_reachable_while F ^m2v_Q vs C' stk' PG' G' tg fn' j t /\
      gas_cut n vs t /\ ~decode_stop G' tg fn' t /\ j.inst_opcode <> INVOKE /\
      step_inst_base j t = Halt te ==>
      ?stk PG G tn fn i s se.
        frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
        i.inst_opcode <> INVOKE /\ step_inst_base i s = Halt se /\
        se.vs_call_ctx = (^m2v_project fn te).vs_call_ctx /\
        dead_result_rel D (Halt se) (Halt (^m2v_project fn te)) /\
        (step_taint j t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
        (step_taint j t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
        (step_taint j t te tg).t_imm SUBSET (step_taint i s se tn).t_imm /\
        ret_taint tg j t SUBSET ret_taint tn i s /\
        se.vs_gas_readings = te.vs_gas_readings``)
Proof
  cheat
QED

(* Its instance past the end of the readings. *)
Theorem m2v_pull_halt_premise:
  ^(bnorm ``^m2v_hyps ==>
    !stk' PG' G' tg fn' j t te.
      frame_reachable_while F ^m2v_Q vs C' stk' PG' G' tg fn' j t /\
      ~decode_stop G' tg fn' t /\ step_inst_base j t = Halt te ==>
      ?stk PG G tn fn i s se.
        frame_reachable F vs C stk PG G tn fn i s /\ active_inst fn i s /\
        i.inst_opcode <> INVOKE /\ step_inst_base i s = Halt se /\
        se.vs_call_ctx = (^m2v_project fn te).vs_call_ctx /\
        dead_result_rel D (Halt se) (Halt (^m2v_project fn te)) /\
        (step_taint j t te tg).t_stor SUBSET (step_taint i s se tn).t_stor /\
        (step_taint j t te tg).t_trans SUBSET (step_taint i s se tn).t_trans /\
        (step_taint j t te tg).t_imm SUBSET (step_taint i s se tn).t_imm /\
        ret_taint tg j t SUBSET ret_taint tn i s``)
Proof
  strip_tac >>
  qpat_x_assum `src_inv_of F _ _ _ _` (qx_choose_then `lo` assume_tac o
    REWRITE_RULE [o2ConcretizeCutScratchTheory.o2_safe_cut_whole]) >>
  mp_tac (Q.INST [`n` |-> `SUC (LENGTH (vs:venom_state).vs_gas_readings)`]
    m2v_pull_halt_premise_upto) >>
  (impl_tac >- asm_rewrite_tac[]) >>
  rewrite_tac[o1SafeUptoTheory.gas_cut_whole] >>
  metis_tac[venomExecPropsTheory.step_inst_base_Halt_not_INVOKE]
QED

(* The new pieces under the rows. *)



(* Its Halt twin over the pullback relation, for m2v_pull_halt_premise: a
   target step that halts is a source step that does not error, at either
   disjunct of m2v_pull. *)
Theorem m2v_pull_source_halt_progress:
  ^(bnorm ``^m2v_hyps /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    step_inst_base j t = Halt te ==>
    !e. step_inst_base i s <> Error e``)
Proof
  cheat
QED


fun m2v_apply_forward_kernel kernel suppliers =
  MP (SPEC_ALL kernel)
    (LIST_CONJ (map (fn th => GENL (free_vars (concl th)) th) suppliers))

val m2v_promoted_suppliers =
  [m2v_next_slots, m2v_rewrite_supply_cursor, m2v_step_taint_bound]

(* TEMPORARILY CHEATED - statement retargeted from m2v_active_pair to
   m2v_pair (one relation for the run stage); the proof below was for
   the old relation and is kept for the prover lane.
Proof
  rpt strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by metis_tac[contextRawReachableTheory.raw_reachable_active,
    frameRawProjectionTheory.frame_reachable_raw, m2v_row8_source_facts, EVERY_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `inst.inst_outputs = []` by (drule_all fn_inst_wf_MEM >> simp[inst_wf_def]) >>
  drule_all m2v_store_dispatch >> strip_tac >>
  rename1 `MEM (ao,pvar,32) (m2v_promo_list fn)` >>
  rename1 `inst.inst_operands = [Var ao; value]` >>
  `!v. value = Var v ==> v NOTIN m2v_fresh_vars fn` by
    (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `pvar IN m2v_fresh_vars fn` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  drule_all m2v_store_steps >> disch_then (qspec_then `pvar` strip_assume_tac) >>
  rename1 `lookup_var ao s = SOME a` >>
  rename1 `eval_operand value s = SOME x` >>
  rename1 `word_agree_except (op_taint tn value) x y` >>
  drule_all m2v_promo_store_regions >> strip_tac >>
  `!f root p addr. MEM f stk /\ MEM (root,p,32) (m2v_promo_list f.cf_fn) /\
    lookup_var root f.cf_state = SOME addr ==>
    regions_disjoint (w2n a,32) (w2n addr,32)` by
    (`?ai. MEM ai (fn_insts fn) /\ ai.inst_opcode = ALLOCA /\
           ai.inst_outputs = [ao]` by metis_tac[m2v_promo_list_is_alloca] >>
     pop_assum strip_assume_tac >>
     `FLOOKUP s.vs_allocas ai.inst_id = SOME (w2n a,32)` by metis_tac[] >>
     fs[] >>
     mp_tac (Q.INST [`aid` |-> `ai.inst_id`] m2v_store_saved_regions) >>
     simp[]) >>
  simp[is_terminator_def] >>
  rpt strip_tac >>
  qexistsl_tac [`step_prov PG G inst (mstore (w2n a) x s)`,
               `step_taint inst s (mstore (w2n a) x s) tn`] >>
  conj_tac
  >- (irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
      qexists_tac `0` >> fs[step_inst_non_invoke, is_terminator_def]) >>
  drule_all m2v_mstore_taint >> disch_then (qspec_then `tn` SUBST1_TAC) >>
  qmatch_goalsub_abbrev_tac `tn with t_mem := M` >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u. u.vs_inst_idx`) >> simp[]) >>
  `!i. in_promoted_region fn (mstore (w2n a) x s with vs_inst_idx := i) =
        in_promoted_region fn s` by
    simp[FUN_EQ_THM, in_promoted_region_def, mstore_preserves] >>
  rpt conj_tac
  >- (fs[LIST_REL_EL_EQN] >>
      qpat_x_assum `!n. n < LENGTH stk ==> _` mp_tac >>
      simp[] >> disch_tac >> gen_tac >> disch_tac >>
      rename1 `n < LENGTH stk'` >>
      first_x_assum (qspec_then `n` mp_tac) >> simp[] >> strip_tac >> simp[] >>
      `!root p va. MEM (root,p,32) (m2v_promo_list (EL n stk).cf_fn) /\
        lookup_var root (EL n stk).cf_state = SOME va ==>
        regions_disjoint (w2n a,32) (w2n va,32)` by metis_tac[EL_MEM] >>
      qspecl_then [`w2n a`, `x`, `tn`, `s`, `(EL n stk).cf_fn`,
        `(EL n stk).cf_state`, `(EL n stk').cf_state`, `op_taint tn value`]
        mp_tac m2v_store_saved_word >>
      simp[Abbr `M`] >> impl_tac >- (conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[])
  >- (simp[] >>
      `taint_agree (ctx_has_dalloca C) D
        {i | in_promoted_region fn s i \/
             EXISTS (\f. in_promoted_region f.cf_fn f.cf_state i) stk}
        (tn with t_mem := M) (mstore (w2n a) x s)
        (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        (qpat_assum `taint_agree _ _ _ tn s _`
           (mp_tac o MATCH_MP (REWRITE_RULE [GSYM AND_IMP_INTRO]
             (Q.SPECL [`w2n (a:256 word)`, `x`, `op_taint tn value`] m2v_hidden_mstore))) >>
         simp[Abbr `M`]) >>
      `(update_var pvar y t with
          vs_vars := DRESTRICT (update_var pvar y t).vs_vars
            (COMPL (m2v_fresh_vars fn))) =
        t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn))` by
        simp[m2v_fresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC t.vs_inst_idx`) >>
      qpat_assum `taint_agree _ _ _ (tn with t_mem := M) _ _`
        (mp_tac o Q.INST [`n` |-> `SUC t.vs_inst_idx`] o
         MATCH_MP taint_agree_inst_idx) >> simp[])
  >- (simp[mstore_preserves] >>
      mp_tac (Q.INST [`next` |-> `inst1`, `t'` |-> `update_var pvar y t`]
        m2v_next_slots) >> simp[] >>
      impl_tac >- (fs[active_inst_def, mstore_preserves] >> metis_tac[]) >> simp[])
  >- (fs[allocas_non_overlapping_def, mstore_preserves] >> FIRST_ASSUM ACCEPT_TAC)
  >- (simp[lookup_var_def, mstore_preserves, mstore_def] >>
      fs[lookup_var_def] >> metis_tac[])
  >> mp_tac (Q.SPEC `op_taint tn value` m2v_mstore_pvar_word) >>
  fs[Abbr `M`, lookup_var_def, mload_def] >>
  impl_tac >- (rpt conj_tac >> FIRST_ASSUM ACCEPT_TAC) >> simp[]
QED
*)
Triviality m2v_promoted_mstore_step_clause:
  ^(m2v_rewritten_step_case ``MSTORE``)
Proof
  MATCH_ACCEPT_TAC
    (m2v_apply_forward_kernel m2v_forward_mstore_kernel
      ([m2v_mstore_taint, m2v_mstore_pvar_word, m2v_store_saved_regions,
        m2v_store_saved_word, m2v_promoted_store_no_prov] @ m2v_promoted_suppliers))
QED

(* TEMPORARILY CHEATED - statement retargeted from m2v_active_pair to
   m2v_pair (one relation for the run stage); the proof below was for
   the old relation and is kept for the prover lane.
Proof
  rpt strip_tac >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule frame_reachable_functions_member >> strip_tac >>
  `active_inst fn inst s` by metis_tac[contextRawReachableTheory.raw_reachable_active,
    frameRawProjectionTheory.frame_reachable_raw, m2v_row8_source_facts, EVERY_MEM] >>
  `wf_function fn /\ fn_inst_wf fn /\ ssa_form fn /\ m2v_fresh_names_disjoint fn` by
    (drule_all m2v_row8_source_facts >> simp[]) >>
  `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `?out. inst.inst_outputs = [out]` by
    (drule_all fn_inst_wf_MEM >> simp[inst_wf_def] >>
     Cases_on `inst.inst_outputs` >> fs[LENGTH_NIL]) >>
  pop_assum strip_assume_tac >>
  drule_all m2v_load_dispatch >> strip_tac >>
  rename1 `MEM (ao,pvar,32) (m2v_promo_list fn)` >>
  `s.vs_inst_idx = t.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u. u.vs_inst_idx`) >> simp[]) >>
  `m2v_promotable_wf fn` by fs[EVERY_MEM] >>
  `IS_SOME (lookup_var pvar t)` by
    (irule m2v_load_slot_bound >> qexistsl_tac [`ao`, `fn`, `inst`, `s`] >> fs[]) >>
  `out NOTIN m2v_fresh_vars fn` by (fs[m2v_fresh_names_disjoint_def] >> metis_tac[MEM]) >>
  `!root p sz. MEM (root,p,sz) (m2v_promo_list fn) ==> root <> out` by
    (rpt strip_tac >> drule m2v_promo_list_is_alloca >> strip_tac >>
     rename1 `ai.inst_opcode = ALLOCA` >>
     `ai = inst` by metis_tac[ssa_alloca_output_unique, MEM] >> fs[]) >>
  drule_all m2v_load_steps >> strip_tac >>
  rename1 `lookup_var ao s = SOME a` >>
  qabbrev_tac `x = mload (w2n a) s` >>
  simp[is_terminator_def] >> rpt strip_tac >>
  qexistsl_tac [`step_prov PG G inst (update_var out x s)`,
    `step_taint inst s (update_var out x s) tn`] >>
  conj_tac
  >- (qpat_assum `s.vs_inst_idx = t.vs_inst_idx` (ONCE_REWRITE_TAC o single o GSYM) >>
      irule (SRULE [mode_step_taint_false] (Q.SPEC `F` frame_reachable_while_next)) >>
      qpat_assum `frame_reachable_while F _ _ _ _ _ _ _ _ _ _` (irule_at Any) >>
      qexists_tac `0` >> fs[step_inst_non_invoke, is_terminator_def]) >>
  `!i. in_promoted_region fn (update_var out x s with vs_inst_idx := i) =
       in_promoted_region fn s` by
    simp[FUN_EQ_THM, in_promoted_region_def, update_var_def] >>
  `step_taint inst s (update_var out x s) tn =
    tn with t_var := set_var_taint tn.t_var [out] (mem_word_taint tn.t_mem (w2n a))` by
    simp[Abbr `x`, m2v_mload_taint] >>
  simp[update_var_preserves] >>
  rpt conj_tac
  >- (fs[mload_def, update_var_def] >> FIRST_ASSUM ACCEPT_TAC)
  >- (`(update_var out y t with
          vs_vars := DRESTRICT (update_var out y t).vs_vars
            (COMPL (m2v_fresh_vars fn))) =
        update_var out y
          (t with vs_vars := DRESTRICT t.vs_vars (COMPL (m2v_fresh_vars fn)))` by
        simp[m2v_nonfresh_update_restricted] >>
      pop_assum (assume_tac o SIMP_RULE (srw_ss()) [] o
        Q.AP_TERM `\u. u with vs_inst_idx := SUC t.vs_inst_idx`) >>
      drule_all taint_agree_update_var >>
      disch_then (qspec_then `out` mp_tac) >>
      disch_then (mp_tac o Q.INST [`n` |-> `SUC t.vs_inst_idx`] o
        MATCH_MP taint_agree_inst_idx) >> simp[])
  >- (mp_tac (Q.INST [`next` |-> `inst1`, `t'` |-> `update_var out y t`]
        m2v_next_slots) >> simp[] >>
      impl_tac >- (fs[active_inst_def, update_var_preserves] >> metis_tac[]) >> simp[])
  >- (fs[allocas_non_overlapping_def, update_var_preserves] >> FIRST_ASSUM ACCEPT_TAC)
  >- (rpt strip_tac >> fs[lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
      `ao' <> out` by metis_tac[] >> fs[] >> metis_tac[])
  >> rpt strip_tac >>
  `ao' <> out /\ pvar' <> out` by metis_tac[m2v_promo_list_in_fresh_vars] >>
  fs[mload_def, lookup_var_def, update_var_def, FLOOKUP_UPDATE] >>
  first_x_assum drule_all >> simp[]
QED
*)
Triviality m2v_promoted_mload_step_clause:
  ^(m2v_rewritten_step_case ``MLOAD``)
Proof
  MATCH_ACCEPT_TAC
    (m2v_apply_forward_kernel m2v_forward_mload_kernel
      (m2v_mload_taint :: m2v_promoted_suppliers))
QED

(* The step clause: outside X, not INVOKE. *)
(* Rewrite cases: m2v_promoted_mstore_step_clause and m2v_promoted_mload_step_clause. *)
Theorem m2v_step_clause:
  ^(m2v_obligation 4)
Proof
  disch_then (fn hyps =>
    let
      fun apply_row row =
        let val rule = MP row hyps in
          match_mp_tac (SPECL (fst (strip_forall (concl rule))) rule) >>
          asm_rewrite_tac []
        end
      val kept = m2v_apply_forward_kernel m2v_forward_kept_kernel
        [m2v_kept_restrict_step, m2v_kept_access_disjoint, m2v_kept_pair_carry,
         m2v_alloca_frame, m2v_alloca_promoted_values]
    in
      rpt gen_tac >> strip_tac >>
      Cases_on `^(bnorm ``inst.inst_opcode = MLOAD /\
        (^m2v_Ti fn inst).inst_opcode = ASSIGN``)` >-
        apply_row m2v_promoted_mload_step_clause >>
      Cases_on `^(bnorm ``inst.inst_opcode = MSTORE /\
        (^m2v_Ti fn inst).inst_opcode = ASSIGN``)` >-
        apply_row m2v_promoted_mstore_step_clause >>
      `^(bnorm ``~(inst.inst_opcode = RETURN /\ ^m2v_Ti fn inst <> inst)``)`
        by fs[] >>
      `^(bnorm ``^m2v_Ti fn inst = inst``)`
        by (match_mp_tac m2v_supply_kept >> asm_rewrite_tac []) >>
      apply_row kept
    end)
QED

Theorem m2v_gas_jump_enters_block:
  ^(bnorm ``^m2v_hyps /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    ~decode_stop G tn fn s /\ MEM i.inst_opcode [JMP; JNZ; DJMP] /\
    step_inst_base i s = OK se ==>
    ?te. step_inst_base i t = OK te /\ ^m2v_Rb fn stk stk' PG se te``)
Proof
  strip_tac >>
  `active_inst fn i s /\ MEM fn C.ctx_functions` by
    (drule frame_reachable_while_unrestricted >> strip_tac >>
     metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,
       frame_reachable_functions_member]) >>
  `wf_function fn /\ fn_inst_wf fn /\ m2v_fresh_names_disjoint fn` by
    metis_tac[m2v_row8_source_facts] >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `inst_wf i` by metis_tac[fn_inst_wf_MEM, active_inst_mem_fn_insts] >>
  `i.inst_outputs = [] /\ is_terminator i.inst_opcode /\ i.inst_opcode <> INVOKE` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >>
     strip_tac >> fs[inst_wf_def, is_terminator_def]) >>
  `~in_revert_forward fn s` by
    (strip_tac >> gvs[in_revert_forward_def] >>
     drule_all_then mp_tac memSafeRunTheory.revert_forward_at_opcode >> simp[]) >>
  mp_tac m2v_step_clause >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `i`, `s`, `t`, `OK se`] mp_tac) >>
  `^(bnorm ``^m2v_Ti fn i = i``)` by fs[m2v_supply_keeps_other_opcodes] >>
  impl_tac >- (asm_rewrite_tac[] >> gvs[]) >>
  simp[] >>
  strip_tac >>
  `taint_ok fn tn i s` by
    (qpat_assum `src_inv_of F o2_ptr_ok D C vs`
       (strip_assume_tac o SIMP_RULE (srw_ss())
          [src_inv_of_def, ptr_discipline_of_run_ok, ptr_run_ok_def]) >>
     qpat_assum `!stk PG G tn fn inst s. frame_reachable_while F _ vs C stk PG G tn fn inst s ==> _`
       (qspecl_then [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`] mp_tac) >>
     simp[ptr_state_ok_def]) >>
  drule_all_then strip_assume_tac taint_agree_jump >>
  mp_tac (Q.SPECL [`i`, `t`, `te`, `m2v_fresh_vars fn`] m2v_kept_restrict_step) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  gvs[] >>
  qpat_assum `taint_agree _ D _ _ se _`
    (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_current_bb` o MATCH_MP taint_agree_frame) >>
  simp[]
QED

Triviality m2v_gas_terminator_silent:
  get_instruction bb s.vs_inst_idx = SOME i /\ is_terminator i.inst_opcode ==>
  gas_events_block fuel C owner bb s = []
Proof
  strip_tac >>
  `i.inst_opcode <> GAS /\ i.inst_opcode <> INVOKE` by
    (conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  simp[Once gasEventsTheory.gas_events_block_def, gasEventsTheory.gas_events_step_def] >>
  Cases_on `step_inst fuel C i s` >> simp[]
QED

Triviality m2v_promoted_return_operands:
  ^(bnorm ``m2v_promo_sizes_bounded fn /\ m2v_return_size_bounded fn /\
    MEM bb fn.fn_blocks /\ MEM inst bb.bb_instructions /\
    inst.inst_opcode = RETURN /\ ^m2v_Ti fn inst <> inst ==>
    ?ao pvar n. MEM (ao,pvar,32) (m2v_promo_list fn) /\
      inst.inst_operands = [Var ao; Lit n] /\ w2n n <= 32 /\
      (^m2v_Ti fn inst).inst_operands = [Var ao; Var pvar]``)
Proof
  simp[m2v_rewrite_inst_supply_def] >> strip_tac >>
  Cases_on `FIND (\(a,_,_). MEM (Var a) inst.inst_operands) (m2v_promo_list fn)` >> gvs[] >>
  rename1 `FIND _ _ = SOME entry` >> PairCases_on `entry` >>
  rename1 `FIND _ _ = SOME (ao,pvar,sz)` >>
  drule_then assume_tac venomInstTheory.FIND_MEM >>
  drule_then (assume_tac o SIMP_RULE (srw_ss()) []) venomInstTheory.FIND_P >>
  `m2v_promote_inst pvar ao sz inst <> [inst]` by
    (strip_tac >> fs[m2v_promote_inst_supply_def]) >>
  drule_all_then strip_assume_tac mem2varBlockSimHelpersTheory.m2v_promote_return_format >>
  `32 <= sz` by
    (qpat_x_assum `m2v_promo_sizes_bounded fn`
       (qspec_then `(ao,pvar,sz)` mp_tac o REWRITE_RULE [m2v_promo_sizes_bounded_def, EVERY_MEM]) >>
     simp[]) >>
  `sz = 32` by decide_tac >> gvs[] >>
  `?n. inst.inst_operands = [Var ao; Lit n] /\ w2n n <= 32` by
    (qpat_x_assum `m2v_return_size_bounded fn`
       (qspecl_then [`bb`, `inst`, `ao`, `pvar`] mp_tac o REWRITE_RULE [m2v_return_size_bounded_def]) >>
     simp[]) >>
  qexistsl_tac [`pvar`, `n`] >>
  fs[m2v_promote_inst_supply_def, fresh_inst_id_def]
QED

Triviality m2v_materialized_return_blocks:
  inst.inst_opcode = RETURN /\ inst.inst_operands = [Var ao; Lit n] /\
  j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pvar] /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  get_instruction bt t.vs_inst_idx = SOME j /\
  get_instruction bt (SUC t.vs_inst_idx) = SOME inst /\
  lookup_var ao s = SOME a /\ lookup_var ao t = SOME a /\ lookup_var pvar t = SOME w ==>
  step_inst_base inst s = Halt (halt_state (set_returndata (read_memory (w2n a) (w2n n) s) s)) /\
  exec_block fuel C bb s = Halt (halt_state (set_returndata (read_memory (w2n a) (w2n n) s) s)) /\
  exec_block fuel C' bt t = Halt (halt_state
     (set_returndata (read_memory (w2n a) (w2n n) (mstore (w2n a) w t))
       (mstore (w2n a) w t with vs_inst_idx := SUC t.vs_inst_idx)))
Proof
  strip_tac >>
  conj_asm1_tac >- simp[step_inst_base_opcode_eqs, eval_operand_def, read_memory_def] >>
  conj_tac >- (rewrite_tac[Once exec_block_def] >> simp[step_inst_non_invoke]) >>
  rewrite_tac[Once exec_block_def] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def,
       eval_operand_def, is_terminator_def] >>
  rewrite_tac[Once exec_block_def] >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def,
       lookup_var_def, mstore_def, read_memory_def] >> fs[lookup_var_def]
QED

Triviality m2v_materialized_return_agree:
  src_inv_of b o2_ptr_ok D C vs /\ frame_reachable b vs C stk PG G tn fn inst s /\
  active_inst fn inst s /\ inst.inst_opcode = RETURN /\ inst.inst_operands = [Var ao; Lit n] /\
  lookup_var ao s = SOME a /\ w2n n <= 32 /\
  word_agree_except {k | w2n a + k IN tn.t_mem} (mload (w2n a) s) w /\
  taint_agree dyn D X tn s (t with vs_vars := tv) /\
  sh = halt_state (set_returndata (read_memory (w2n a) (w2n n) s) s) /\
  th = halt_state (set_returndata (read_memory (w2n a) (w2n n) (mstore (w2n a) w t))
          (mstore (w2n a) w t with vs_inst_idx := pc)) /\
  step_inst_base inst s = Halt sh ==>
  dead_result_rel D (Halt sh) (Halt th)
Proof
  strip_tac >>
  `final_taint b vs C sh (step_taint inst s sh tn) (ret_taint tn inst s)` by
    (simp[final_taint_def] >> qexistsl_tac [`stk`, `PG`, `G`, `tn`, `fn`, `inst`, `s`, `0`] >>
     simp[step_inst_non_invoke]) >>
  `taint_within b D C vs` by fs[src_inv_of_def] >>
  qpat_x_assum `taint_within b _ _ _` (strip_assume_tac o REWRITE_RULE [taint_within_def]) >>
  first_x_assum drule >> strip_tac >>
  irule o1LowerDloadSharedTheory.ld_shared_halt_result >>
  conj_tac >- simp[halt_state_def] >>
  conj_tac >- simp[halt_state_def, set_returndata_def, ld_read_memory_length] >>
  conj_tac
  >- (qexists_tac `ret_taint tn inst s` >> asm_rewrite_tac[] >>
      simp[halt_state_def, set_returndata_def, ld_read_memory_length,
           ret_taint_def, eval_operand_def] >>
      rpt strip_tac >> rename1 `k < w2n n` >>
      `k < 32` by decide_tac >>
      `w2n a + k NOTIN tn.t_mem` by fs[arithmeticTheory.ADD_COMM] >>
      `!u. EL k (read_memory (w2n a) (w2n n) u) = EL k (read_memory (w2n a) 32 u)` by
        simp[o1LowerDloadRangeTransportTheory.ld_read_memory_element] >>
      simp[memoryReadPropsTheory.read_memory_word, mload_mstore_same] >>
      gvs[word_agree_except_def]) >>
  qexistsl_tac [`sh.vs_call_ctx.cc_address`, `step_taint inst s sh tn`] >>
  asm_rewrite_tac[] >>
  qpat_x_assum `taint_agree _ _ _ _ _ _` mp_tac >>
  simp[taint_agree_def, o1LowerDloadSharedTheory.ld_shared_agree_def,
       halt_state_def, set_returndata_def, mstore_def,
       step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def]
QED

(* The block clause at a promoted RETURN, whose rewrite is the one that is
   not one-for-one. *)
Theorem m2v_promoted_return_block_clause:
  ^(m2v_close_mode (m2v_block_clause_at m2v_mode
      ``inst.inst_opcode = RETURN /\ ^m2v_Ti fn inst <> inst``))
Proof
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn inst s` by (fs[Once frame_reachable_cases] >> metis_tac[]) >>
  `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
  `wf_function fn /\ m2v_fresh_names_disjoint fn` by metis_tac[m2v_row8_source_facts] >>
  drule_then assume_tac lookup_block_MEM >>
  `bb_well_formed bb` by fs[wf_function_def, EVERY_MEM] >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst` by
    fs[get_instruction_def, AllCaseEqs()] >>
  `MEM inst bb.bb_instructions` by metis_tac[EL_MEM] >>
  `m2v_promo_sizes_bounded fn /\ m2v_return_size_bounded fn /\ m2v_promotable_wf fn` by fs[EVERY_MEM] >>
  drule_all_then strip_assume_tac m2v_promoted_return_operands >>
  `t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_inst_idx`) >> simp[]) >>
  drule_then (qspecl_then [`fn`, `fsup fn`] (qx_choose_then `sb` assume_tac)) m2v_lookup_supply_block >>
  `^(bnorm ``^m2v_Tb fn bb``) = bb with bb_instructions :=
    FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions)` by
    (`bb.bb_label = s.vs_current_bb` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
     Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
     fs[m2v_transform_function_supply_raw_def]) >>
  drule_all_then (qspecl_then [`sb`, `isup`, `fn`] (qx_choose_then `j` strip_assume_tac))
    m2v_supply_block_cursor >>
  `j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pvar]` by
    fs[instruction_component_equality] >>
  Cases_on `lookup_var ao s`
  >- (qpat_x_assum `terminates _` mp_tac >> rewrite_tac[Once exec_block_def] >>
      simp[step_inst_non_invoke, step_inst_base_opcode_eqs, eval_operand_def, terminates_def]) >>
  rename1 `lookup_var ao s = SOME a` >>
  `~decode_stop G tn fn s` by
    (drule frame_reachable_outside_decode_window >>
     simp[decodeAbortDefsTheory.pure_decode_opcode_def, decodeAbortDefsTheory.operand_only_opcode_def]) >>
  drule_all_then assume_tac m2v_reached_taint_ok >>
  `op_taint tn (Var ao) = {}` by
    ((qpat_x_assum `taint_ok fn tn inst s` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[] >> (metisTools.METIS_TAC []))) >>
  `ao NOTIN m2v_fresh_vars fn` by (drule_all m2v_inst_names_not_fresh >> simp[]) >>
  `lookup_var ao t = SOME a` by
    (drule_all (Q.INST [`op` |-> `Var ao`] taint_agree_operand_clean) >>
     simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]) >>
  `IS_SOME (lookup_var pvar t)` by
    (irule m2v_pvars_set_use_is_some >> qexistsl_tac [`ao`, `bb`, `fn`, `s.vs_inst_idx`] >> simp[]) >>
  `?w. lookup_var pvar t = SOME w /\
       word_agree_except {k | w2n a + k IN tn.t_mem} (mload (w2n a) s) w` by
    ((first_x_assum (qspecl_then [`ao`, `pvar`, `a`] mp_tac) >> asm_rewrite_tac[] >> (metisTools.METIS_TAC []))) >>
  pop_assum strip_assume_tac >>
  mp_tac (Q.INST [`bt` |-> `^(bnorm ``^m2v_Tb fn bb``)`] m2v_materialized_return_blocks) >>
  impl_tac >- simp[] >> strip_tac >>
  asm_rewrite_tac[] >> simp_tac (srw_ss()) [] >>
  irule m2v_materialized_return_agree >> rpt (first_assum (irule_at Any)) >> simp[]
  >> (metisTools.METIS_TAC [])
QED

val m2v_promoted_return_block_clause = m2v_at_false m2v_promoted_return_block_clause

Theorem m2v_gas_tail_row:
  ^(bnorm ``^m2v_hyps /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\
    ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
    is_terminator i.inst_opcode ==>
    ?extra.
      gas_events_block fuel C' owner (^m2v_Tb fn bb) t =
        gas_events_block fuel C owner bb s ++ extra /\
      ^(m2v_ends ``^m2v_Rb fn stk stk' PG``
          ``exec_block fuel C bb s`` ``exec_block fuel C' (^m2v_Tb fn bb) t``)``)
Proof
  strip_tac >>
  `MEM fn C.ctx_functions` by
    (drule frame_reachable_while_unrestricted >> strip_tac >>
     metis_tac[frame_reachable_functions_member]) >>
  `bb_well_formed bb` by
    metis_tac[m2v_row8_source_facts, wf_function_def, lookup_block_MEM] >>
  `bb.bb_label = s.vs_current_bb` by metis_tac[venomExecProofsTheory.lookup_block_label] >>
  `t.vs_inst_idx = s.vs_inst_idx` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_inst_idx`) >> simp[]) >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac) m2v_lookup_supply_block >>
  `lookup_block s.vs_current_bb (^(bnorm ``^m2v_Tf fn``)).fn_blocks =
    SOME (bb with bb_instructions :=
      FST (m2v_rewrite_insts_supply (m2v_promo_list fn) sb bb.bb_instructions))` by
    (Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
     fs[m2v_transform_function_supply_raw_def]) >>
  mp_tac (Q.INST [`fn` |-> `fn`, `su` |-> `sb`, `k` |-> `s.vs_inst_idx`]
    m2v_supply_block_cursor) >> impl_tac >- simp[] >> strip_tac >>
  qabbrev_tac `bt = ^(bnorm ``^m2v_Tb fn bb``)` >>
  `get_instruction bt t.vs_inst_idx = SOME j` by fs[Abbr `bt`] >>
  `gas_events_block fuel C owner bb s = []` by (irule m2v_gas_terminator_silent >> simp[]) >>
  `i.inst_opcode <> INVOKE` by metis_tac[is_terminator_not_invoke] >>
  `t.vs_halted = s.vs_halted` by
    (drule taint_agree_frame >>
     disch_then (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_halted`) >> simp[]) >>
  Cases_on `^(bnorm ``i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i``)`
  >- (`j.inst_opcode = MSTORE` by fs[instruction_component_equality] >>
      `get_instruction bt (SUC t.vs_inst_idx) = SOME i` by fs[Abbr `bt`] >>
      `gas_events_block fuel C' owner bt t = []` by
        (mp_tac (Q.SPECL [`fuel`, `C'`, `owner`, `bt`, `t`, `j`]
           gasEventsTheory.gas_events_block_at) >> impl_tac >- first_assum ACCEPT_TAC >>
         disch_then (fn eq => PURE_REWRITE_TAC [eq, gasEventsTheory.gas_events_step_def]) >>
         Cases_on `step_inst fuel C' j t` >>
         asm_simp_tac (srw_ss()) [is_terminator_def] >>
         irule m2v_gas_terminator_silent >> qexists_tac `i` >>
         qpat_assum `get_instruction bt (SUC t.vs_inst_idx) = SOME i` mp_tac >>
         qpat_assum `t.vs_inst_idx = s.vs_inst_idx` (fn eq => REWRITE_TAC [eq]) >>
         simp[]) >>
      `!u. exec_block fuel C bb s <> OK u` by
        (PURE_ONCE_REWRITE_TAC [exec_block_def] >> simp[step_inst_non_invoke] >>
         gen_tac >> Cases_on `step_inst_base i s` >> simp[] >>
         drule_all step_inst_base_ok_terminator_jump >> simp[]) >>
      qexists_tac `[]` >> simp[] >>
      mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST [`BlockRel` |-> `^m2v_block_rel`]
        m2v_promoted_return_block_clause)) >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`fuel`, `stk`, `stk'`, `PG`, `G`, `tn`, `tg`,
                             `fn`, `bb`, `i`, `s`, `t`] mp_tac) >>
      asm_rewrite_tac[] >>
      Cases_on `exec_block fuel C bb s` >>
      simp[passSimulationDefsTheory.terminates_def, Abbr `bt`]
      >- (qpat_assum `!u. OK v <> OK u`
            (qspec_then `v` mp_tac) >> fs[])
      >- (simp[dead_result_rel_def] >> BasicProvers.TOP_CASE_TAC >> simp[]) >>
      simp[]) >>
  `i.inst_opcode <> MLOAD /\ i.inst_opcode <> MSTORE` by
    (conj_tac >> strip_tac >> fs[is_terminator_def]) >>
  `^(bnorm ``^m2v_Ti fn i = i``)` by
    (match_mp_tac m2v_supply_kept >> asm_rewrite_tac[] >> simp[]) >>
  `j = i` by fs[instruction_component_equality] >>
  qpat_x_assum `j = i` SUBST_ALL_TAC >>
  `gas_events_block fuel C' owner bt t = []` by (irule m2v_gas_terminator_silent >> simp[]) >>
  qexists_tac `[]` >> simp[] >>
  PURE_ONCE_REWRITE_TAC [exec_block_def] >>
  simp[step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >> simp[]
  >- (rename1 `step_inst_base i s = OK se` >>
      `MEM i.inst_opcode [JMP; JNZ; DJMP]` by
        (drule_all_then mp_tac step_inst_base_ok_terminator_jump >> simp[]) >>
      mp_tac (Q.INST [`se` |-> `se`] m2v_gas_jump_enters_block) >>
      impl_tac >- asm_rewrite_tac[] >> strip_tac >>
      `te.vs_halted = se.vs_halted` by metis_tac[step_inst_base_OK_preserves_halted] >>
      Cases_on `se.vs_halted` >> fs[])
  >- (mp_tac m2v_step_clause >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `i`, `s`, `t`, `Halt v`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> gvs[]) >>
      simp[dead_result_rel_def] >> Cases_on `step_inst_base i t` >> simp[])
  >- (mp_tac m2v_step_clause >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`, `fn`, `i`, `s`, `t`, `IntRet i' v`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> gvs[]) >>
      Cases_on `step_inst_base i t` >> simp[])
QED

Theorem m2v_gas_step_row:
  ^(bnorm ``^m2v_hyps /\ ^m2v_callee_events /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\ ^m2v_paired fn i j /\
    ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
    ~is_terminator i.inst_opcode ==>
    ?extra.
      gas_events_step fuel C' owner j t = gas_events_step fuel C owner i s ++ extra /\
      ^(m2v_ends ``\u v. ^m2v_Rs fn stk stk' PG
            (u with vs_inst_idx := SUC s.vs_inst_idx)
            (v with vs_inst_idx := SUC t.vs_inst_idx)``
          ``step_inst fuel C i s`` ``step_inst fuel C' j t``)``)
Proof
  strip_tac >>
  Cases_on `i.inst_opcode = INVOKE`
  >- (mp_tac m2v_gas_invoke_row >> impl_tac >- asm_rewrite_tac[] >> simp[]) >>
  `i.inst_opcode <> RETURN` by (strip_tac >> fs[is_terminator_def]) >>
  qabbrev_tac `ji = ^(bnorm ``^m2v_Ti fn i``)` >>
  `j.inst_opcode = ji.inst_opcode` by
    (qpat_assum `(j with inst_id := _) = ji`
      (mp_tac o Q.AP_TERM `\u:instruction. u.inst_opcode`) >> simp[]) >>
  `MEM j.inst_opcode [ALLOCA; GAS; INVOKE] ==> j = i` by
    (strip_tac >>
     `~MEM ji.inst_opcode [ASSIGN; MSTORE]` by
       (qpat_assum `j.inst_opcode = ji.inst_opcode` (SUBST1_TAC o SYM) >> fs[]) >>
     `ji = i` suffices_by simp[] >>
     qunabbrev_tac `ji` >> irule m2v_control_rewrite_kept >> asm_rewrite_tac[]) >>
  `i.inst_opcode = GAS ==> j = i` by
    (strip_tac >> `ji = i` suffices_by simp[] >>
     fs[Abbr `ji`, m2v_supply_keeps_other_opcodes]) >>
  `j.inst_opcode <> INVOKE` by metis_tac[MEM] >>
  `gas_events_step fuel C' owner j t = gas_events_step fuel C owner i s` by
    (simp[gasEventsTheory.gas_events_step_def] >>
     Cases_on `i.inst_opcode = GAS` >> fs[] >> metis_tac[MEM]) >>
  `nonalloc_id_eq j ji` by
    (Cases_on `j.inst_opcode = ALLOCA`
     >- (`j = i` by metis_tac[MEM] >>
         `ji = i` by fs[Abbr `ji`, m2v_supply_keeps_other_opcodes] >>
         qpat_x_assum `j = i` SUBST_ALL_TAC >>
         qpat_x_assum `ji = i` SUBST_ALL_TAC >> simp[nonalloc_id_eq_def]) >>
     qpat_assum `(j with inst_id := _) = ji` (SUBST1_TAC o SYM) >>
     simp[nonalloc_id_eq_def]) >>
  `step_inst_base j t = step_inst_base ji t` by metis_tac[nonalloc_id_step_base] >>
  qexists_tac `[]` >> simp[step_inst_non_invoke] >>
  Cases_on `step_inst_base i s` >> simp[]
  >- (rename1 `step_inst_base i s = OK se` >>
      `active_inst fn i s /\ MEM fn C.ctx_functions` by
        (drule frame_reachable_while_unrestricted >> strip_tac >>
         metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,
           frame_reachable_functions_member]) >>
      `wf_function fn` by metis_tac[m2v_row8_source_facts] >>
      `?next. active_inst fn next (se with vs_inst_idx := SUC s.vs_inst_idx)` by
        (`se.vs_current_bb = s.vs_current_bb` by
           metis_tac[venomInstProofsTheory.step_preserves_control_flow, step_inst_non_invoke] >>
         fs[active_inst_def, wf_function_def] >>
         `bb_well_formed bb` by metis_tac[] >>
         qexists_tac `bb` >> asm_rewrite_tac[] >>
         irule venomExecPropsTheory.non_terminator_not_last >> asm_rewrite_tac[]) >>
      mp_tac m2v_step_clause >>
      impl_tac >- asm_rewrite_tac[] >>
      disch_then (qspecl_then [`stk`, `stk'`, `PG`, `G`, `tn`, `tg`,
                             `fn`, `i`, `s`, `t`, `OK se`] mp_tac) >>
      impl_tac >- (asm_rewrite_tac[] >> simp[Abbr `ji`]) >>
      qpat_assum `Abbrev (ji = _)`
        (fn th => REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
      simp[] >> strip_tac >>
      qexists_tac `te` >> conj_tac >- first_assum ACCEPT_TAC >>
      qpat_assum `!inst. active_inst fn inst _ ==> _` (drule_then strip_assume_tac) >>
      qexistsl_tac [`G1`, `tn1`, `tg1`, `next`] >>
      asm_rewrite_tac[])
  >- metis_tac[opcodeClassTheory.step_inst_base_no_halt]
  >- (drule opcodeClassTheory.step_inst_base_intret_opcodes >>
      strip_tac >> fs[is_terminator_def])
QED

Triviality m2v_gas_pair_at:
  ^(bnorm ``wf_function fn /\ lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
    get_instruction bb s.vs_inst_idx = SOME i /\ ^m2v_Rs fn stk stk' PG s t ==>
    ?G tn tg. ^m2v_pair vs C D stk stk' PG G tn tg fn i s t``)
Proof
  strip_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule frame_reachable_while_unrestricted >> strip_tac >>
  drule o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >>
  strip_tac >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  gvs[] >> qexistsl_tac [`G`, `tn`, `tg`] >> asm_rewrite_tac[]
QED

Triviality m2v_gas_block_after_phis:
  ^(bnorm ``wf_function fn /\ ^m2v_Rb fn stk stk' PG u v /\
    lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
    lookup_block v.vs_current_bb (^m2v_Tf fn).fn_blocks = SOME bt /\
    eval_phis u bb.bb_instructions = OK p ==>
    ?q. eval_phis v bt.bb_instructions = OK q /\
        ^m2v_Rs fn stk stk' PG (p with vs_inst_idx := phi_prefix_length bb.bb_instructions)
          (q with vs_inst_idx := phi_prefix_length bt.bb_instructions)``)
Proof
  strip_tac >>
  `MEM bb fn.fn_blocks /\ bb_well_formed bb` by
    metis_tac[lookup_block_MEM, wf_function_def] >>
  drule_then assume_tac phi_prefix_length_lt_wf >>
  qabbrev_tac `s = p with vs_inst_idx := phi_prefix_length bb.bb_instructions` >>
  `s.vs_current_bb = u.vs_current_bb` by
    (simp[Abbr `s`] >> metis_tac[eval_phis_preserves_current_bb]) >>
  qabbrev_tac `i = EL s.vs_inst_idx bb.bb_instructions` >>
  `active_inst fn i s` by
    (simp[active_inst_def] >> qexists_tac `bb` >>
     simp[Abbr `s`, Abbr `i`] >> metis_tac[lookup_block_label]) >>
  qpat_assum `!s1 inst. enters_block fn u s1 /\ _ ==> _`
    (qspecl_then [`s`, `i`] mp_tac) >>
  impl_tac >- simp[enters_block_def, Abbr `s`] >>
  strip_tac >> gvs[enters_block_def] >>
  qexistsl_tac [`G`, `tn`, `tg`, `i`] >>
  asm_rewrite_tac[]
QED

Triviality m2v_gas_pair_cursor:
  ^(bnorm ``^m2v_Rs fn stk stk' PG s t ==> t.vs_inst_idx = s.vs_inst_idx``)
Proof
  strip_tac >> drule taint_agree_frame >>
  disch_then (mp_tac o Q.AP_TERM `\u:venom_state. u.vs_inst_idx`) >> simp[]
QED

Triviality m2v_gas_block_lookup:
  ^(bnorm ``lookup_block lbl fn.fn_blocks = SOME bb ==>
    lookup_block lbl (^m2v_Tf fn).fn_blocks = SOME (^m2v_Tb fn bb)``)
Proof
  strip_tac >>
  `lbl = bb.bb_label` by metis_tac[lookup_block_label] >>
  drule_then (qspecl_then [`fn`, `fsup (fn:ir_function)`] strip_assume_tac)
    m2v_lookup_supply_block >>
  Cases_on `m2v_rewrite_blocks_supply (m2v_promo_list fn) (fsup fn) fn.fn_blocks` >>
  gvs[m2v_transform_function_supply_raw_def]
QED

val m2v_block_Rs = ``\fn bb stk stk' (PG:(num # num) option list)
    (u:venom_state) (v:venom_state).
  lookup_block u.vs_current_bb fn.fn_blocks = SOME bb /\
  ^m2v_Rs fn stk stk' PG u v``

Triviality m2v_gas_block_step:
  ^(bnorm ``^m2v_hyps /\ ^m2v_callee_events /\ wf_function fn /\
    ^m2v_block_Rs fn bb stk stk' PG s t /\ ^m2v_paired fn i j /\
    get_instruction bb s.vs_inst_idx = SOME i /\ ~is_terminator i.inst_opcode /\
    ~decode_abort_prefix_at bb s /\ ~revert_forward_at bb s.vs_inst_idx ==>
    ?extra.
      gas_events_step fuel C' owner j t = gas_events_step fuel C owner i s ++ extra /\
      ^(m2v_ends ``\u1 v1. ^m2v_block_Rs fn bb stk stk' PG
        (u1 with vs_inst_idx := SUC s.vs_inst_idx)
        (v1 with vs_inst_idx := SUC t.vs_inst_idx)``
        ``step_inst fuel C i s`` ``step_inst fuel C' j t``)``)
Proof
  strip_tac >>
  mp_tac (m2v_gas_pair_at) >>
  impl_tac >- (asm_rewrite_tac[] >> qexistsl_tac [`G`, `tn`, `tg`, `i'`] >>
               asm_rewrite_tac[]) >>
  disch_then (qx_choose_then `g` (qx_choose_then `ts` (qx_choose_then `tt` strip_assume_tac))) >>
  `~decode_stop g ts fn s /\ ~in_revert_forward fn s` by
    simp[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def, in_revert_forward_def] >>
  mp_tac (Q.INST [`G` |-> `g`, `tn` |-> `ts`, `tg` |-> `tt`] m2v_gas_step_row) >>
  impl_tac >- asm_rewrite_tac[] >>
  Cases_on `step_inst fuel C i s` >> simp[]
  >- (strip_tac >>
      drule_all_then strip_assume_tac venomInstProofsTheory.step_preserves_control_flow >>
      rename1 `step_inst fuel _ j t = OK v1` >>
      qexists_tac `v1` >> simp[] >>
      qexistsl_tac [`G'`, `tn'`, `tg'`, `i''`] >> asm_rewrite_tac[]) >>
  metis_tac[]
QED

Theorem m2v_gas_block_events:
  ^(bnorm ``^m2v_hyps /\ ^m2v_callee_events /\ MEM fn C.ctx_functions /\
    ^m2v_block_Rs fn bb stk stk' PG s t ==>
    ?extra.
      gas_events_block fuel C' owner (^m2v_Tb fn bb) t =
        gas_events_block fuel C owner bb s ++ extra /\
      ^(m2v_ends ``^m2v_Rb fn stk stk' PG``
        ``exec_block fuel C bb s`` ``exec_block fuel C' (^m2v_Tb fn bb) t``)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb fn.fn_blocks /\ wf_function fn` by
    metis_tac[lookup_block_MEM, m2v_row8_source_facts] >>
  mp_tac m2v_gas_block_shape >> impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST
    [`ctx` |-> `C`, `ctx'` |-> `C'`, `bb'` |-> `^m2v_Tb fn bb`,
     `A` |-> `^m2v_paired fn`, `Rs` |-> `^m2v_block_Rs fn bb stk stk' PG`,
     `Rb` |-> `^m2v_Rb fn stk stk' PG`, `Rr` |-> `^m2v_Rr fn stk stk' PG`,
     `Rf` |-> `K (K T):venom_state -> venom_state -> bool`]
    o2RunGasPrefixScratchTheory.gas_events_block_held_prefix)) >>
  impl_tac
  >- (asm_rewrite_tac[] >> rpt conj_tac
      >- (map_every qx_gen_tac [`i`, `j`, `s0`, `t0`] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          `t0.vs_inst_idx = s0.vs_inst_idx` by
            (mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`] m2v_gas_pair_cursor) >>
             asm_rewrite_tac[]) >>
          `LENGTH xs' = LENGTH xs` by metis_tac[LIST_REL_LENGTH] >>
          `i = EL s0.vs_inst_idx xs /\ j = EL t0.vs_inst_idx xs'` by
            (qpat_x_assum `get_instruction bb s0.vs_inst_idx = SOME i` mp_tac >>
             qpat_x_assum `get_instruction _ t0.vs_inst_idx = SOME j` mp_tac >>
             `s0.vs_inst_idx < LENGTH xs' /\
               s0.vs_inst_idx < LENGTH xs + 1 /\
               s0.vs_inst_idx < LENGTH ins + LENGTH xs /\
               s0.vs_inst_idx < LENGTH xs' + (LENGTH ins + 1)` by decide_tac >>
             asm_simp_tac (srw_ss()) [get_instruction_def, EL_APPEND_EQN] >>
             rpt strip_tac >> fs[] >>
             qpat_x_assum `(if _ then _ else _) = j` mp_tac >>
             qpat_assum `s0.vs_inst_idx < LENGTH ins + LENGTH xs`
               (fn th => PURE_REWRITE_TAC[th, COND_CLAUSES]) >> simp[]) >>
          `~is_terminator i.inst_opcode /\ ~is_terminator j.inst_opcode` by
            fs[EVERY_EL] >>
          asm_rewrite_tac[] >>
          mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`] m2v_gas_block_step) >>
          impl_tac >- asm_rewrite_tac[] >> simp[])
      >- (map_every qx_gen_tac [`s0`, `t0`] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          `get_instruction bb s0.vs_inst_idx = SOME x` by
            fs[get_instruction_def, EL_APPEND_EQN] >>
          qpat_x_assum `s0.vs_inst_idx = LENGTH xs` (K ALL_TAC) >>
          mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`, `i` |-> `x`] m2v_gas_pair_at) >>
          impl_tac >- asm_rewrite_tac[] >> strip_tac >>
          `~decode_stop G tn fn s0 /\ ~in_revert_forward fn s0` by
            fs[decode_stop_def, decodeAbortDefsTheory.in_decode_abort_prefix_def, in_revert_forward_def] >>
          mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`, `i` |-> `x`] m2v_gas_tail_row) >>
          impl_tac >- asm_rewrite_tac[] >> simp[]) >>
      map_every qx_gen_tac [`s0`, `t0`] >>
      disch_then (map_every assume_tac o CONJUNCTS) >>
      mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`] m2v_gas_pair_cursor) >>
      asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`s`, `t`] mp_tac) >>
  impl_tac
  >- (asm_rewrite_tac[] >>
      `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
      qpat_x_assum `?G tn tg i. _` strip_assume_tac >>
      drule frame_reachable_while_unrestricted >> strip_tac >>
      drule o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active >> strip_tac >>
      drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
      gvs[get_instruction_def] >> decide_tac) >>
  simp[]
QED

Theorem m2v_gas_function_events:
  ^(bnorm ``^m2v_hyps ==> ^m2v_callee_events``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  completeInduct_on `fuel` >>
  map_every qx_gen_tac [`fn`, `stk`, `stk'`, `PG`, `s`, `t`] >>
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function fn` by metis_tac[m2v_row8_source_facts] >>
  mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV) (Q.INST
    [`n` |-> `fuel`, `ctx` |-> `C`, `ctx'` |-> `C'`, `fn'` |-> `^m2v_Tf fn`,
     `BR` |-> `\b bt. bt = ^m2v_Tb fn b`, `Rs` |-> `^m2v_Rs fn stk stk' PG`,
     `Rb` |-> `^m2v_Rb fn stk stk' PG`, `Rr` |-> `^m2v_Rr fn stk stk' PG`,
     `Rf` |-> `K (K T):venom_state -> venom_state -> bool`]
    o2RunGasPrefixScratchTheory.gas_events_blocks_aligned)) >>
  impl_tac
  >- (simp[m2v_supply_first_label] >> rpt conj_tac
      >- (rpt gen_tac >> strip_tac >> irule m2v_gas_block_lookup >> asm_rewrite_tac[])
      >- (rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
          rename1 `eval_phis u bb.bb_instructions = OK p` >>
          rename1 `lookup_block u.vs_current_bb fn.fn_blocks = SOME bb` >>
          `^(bnorm ``lookup_block v.vs_current_bb (^m2v_Tf fn).fn_blocks =
            SOME (^m2v_Tb fn bb)``)` by
            (mp_tac (Q.INST [`lbl` |-> `u.vs_current_bb`] m2v_gas_block_lookup) >>
             simp[]) >>
          mp_tac (CONV_RULE (REDEPTH_CONV BETA_CONV)
            (Q.INST [`bt` |-> `^m2v_Tb fn bb`] m2v_gas_block_after_phis)) >>
          impl_tac >- simp[] >> simp[])
      >- (map_every qx_gen_tac [`bb`, `s0`, `t0`, `k`] >>
          disch_then (map_every assume_tac o CONJUNCTS) >>
          qpat_assum `!m. m < fuel ==> _` (qspec_then `k` mp_tac) >>
          impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
          mp_tac (Q.INST [`s` |-> `s0`, `t` |-> `t0`, `fuel` |-> `k`,
                         `owner` |-> `fn.fn_name`] m2v_gas_block_events) >>
          impl_tac
          >- (asm_rewrite_tac[] >> qpat_x_assum `?G tn tg i. _` strip_assume_tac >>
              qexistsl_tac [`G`, `tn`, `tg`, `i`] >> fs[] >>
              rpt conj_tac >> first_assum ACCEPT_TAC) >>
          simp[])) >>
  disch_then (qspecl_then [`s`, `t`] mp_tac) >>
  asm_rewrite_tac[] >> simp[]
QED

Theorem m2v_gas_prefix_in:
  ^(bnorm ``^m2v_hyps ==>
    !name fn fn' lbl lbl' fuel.
      C.ctx_entry = SOME name /\ lookup_function name C.ctx_functions = SOME fn /\
      fn_entry_label fn = SOME lbl /\
      lookup_function name C'.ctx_functions = SOME fn' /\ fn_entry_label fn' = SOME lbl' ==>
      ?fuel' extra.
        gas_events_blocks fuel' C' fn'
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl'; vs_inst_idx := 0|>) =
        gas_events_blocks fuel C fn
          (vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>) ++ extra``)
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  `MEM fn C.ctx_functions` by metis_tac[lookup_function_MEM] >>
  `^(bnorm ``lookup_function name C'.ctx_functions = SOME (^m2v_Tf fn)``)` by
    (qpat_assum `C' = _` SUBST1_TAC >> simp[] >>
     qspecl_then [`name`, `C.ctx_functions`, `^(bnorm ``^m2v_Tf``)`]
       mp_tac lookup_function_map >> simp[m2v_supply_first_label]) >>
  `^(bnorm ``fn' = ^m2v_Tf fn``)` by metis_tac[optionTheory.SOME_11] >>
  `lbl' = lbl` by metis_tac[m2v_supply_first_label, optionTheory.SOME_11] >>
  qabbrev_tac `s = vs with <|vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0|>` >>
  mp_tac m2v_entry_clause >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`name`, `fn`, `lbl`] mp_tac) >>
  impl_tac >- asm_rewrite_tac[] >> strip_tac >>
  mp_tac m2v_gas_function_events >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (qspecl_then [`fn`, `[]`, `[]`, `[]`, `s`, `s`] mp_tac) >>
  impl_tac >- fs[Abbr `s`] >>
  disch_then (qx_choose_then `suffix` (fn th =>
    qexistsl_tac [`fuel`, `suffix`] >> mp_tac (CONJUNCT1 th))) >>
  fs[Abbr `s`]
QED

(* Candidate statements for the mode-generic ports. *)
val m2v_step_clause_mode_statement =
  m2v_close_mode (m2v_obligation_at m2v_mode 4)

val m2v_pullback_mode_statement =
  let
    val return_size = ``EVERY m2v_return_size_bounded C.ctx_functions``
    val hyps = list_mk_conj (List.filter (fn h => not (aconv h return_size))
      (strip_conj (m2v_hyps_at m2v_mode)))
  in
    m2v_close_mode (bnorm ``^hyps ==>
      !stk' PG' G' tg fn' j t.
        frame_reachable_while ^m2v_mode ^m2v_Q vs C' stk' PG' G' tg fn' j t ==>
        pullback_at ^m2v_mode ^m2v_Q vs C (^(m2v_pull_at m2v_mode) vs C D)
          stk' PG' G' tg fn' j t``)
  end


val m2v_guarded_arguments_exists_statement =
  m2v_close_mode ``
    frame_reachable_while ^m2v_mode ^m2v_Q vs C stk PG G tn fn i s /\
    ptr_run_ok ^m2v_mode lo C vs ==> ?low small oms om.
      LIST_REL (\f g. g = f with cf_tvar := g.cf_tvar) low stk /\
      origin_frame_reachable vs C low PG G small fn i s oms om /\
      argument_frame (dyn_site C vs) low oms PG om /\
      argument_stack (dyn_site C vs) low oms``

val m2v_guarded_arguments_exact_statement =
  let
    (* Use the least relation closed under the existing origin rules with
       the next-step and call-entry taint updates parameterized by mode. *)
    val point = ``origin_frame_reachable vs C stk PG G tn fn i s oms om``
    val relation = fst (strip_comb point)
    val origin = mk_var ("origin", type_of relation)
    val replace_relation = [relation |-> origin]
    val invoke = mk_var ("inv", ``:instruction``)
    val taint_updates =
      [``step_taint`` |-> ``mode_step_taint ^m2v_mode``,
       ``tn with t_var := FEMPTY`` |-> ``callee_entry_taint ^m2v_mode G tn callee ^invoke``]
    fun at_mode rule =
      let val (vars, body) = strip_forall rule
      in list_mk_forall (vars, subst (replace_relation @ taint_updates) body) end
    val old_rules = strip_conj (concl origin_frame_reachable_rules)
    val rules = list_mk_conj (map at_mode old_rules)
    val _ = app (fn {residue, ...} =>
      if can (find_term (aconv residue)) rules then ()
      else raise Fail ("Origin update missing: " ^ term_to_string residue ^ "\n" ^
        term_to_string rules)) taint_updates
    val at_false = subst [m2v_mode |-> boolSyntax.F] rules
    val restored = rhs (concl
      (PURE_REWRITE_CONV [mode_step_taint_false, callee_entry_taint_false] at_false))
    val _ = if aconv restored (subst replace_relation (list_mk_conj old_rules))
      then () else raise Fail "Mem2Var mode origin rules differ at F"
    val reachable = mk_forall (origin, mk_imp (rules, subst replace_relation point))
  in
    m2v_close_mode ``
      frame_reachable_while ^m2v_mode ^m2v_Q vs C stk PG G tn fn i s /\
      ptr_run_ok ^m2v_mode lo C vs ==> ?oms om.
        ^reachable /\ argument_frame (dyn_site C vs) stk oms PG om /\
        argument_stack (dyn_site C vs) stk oms``
  end

val _ = app (fn (name, tm) =>
  if null (free_vars tm) then print (name ^ ": 0 free variables\n")
  else raise Fail ("Unbound variables in " ^ name))
  [("m2v_step_clause_mode_statement", m2v_step_clause_mode_statement),
   ("m2v_pullback_mode_statement", m2v_pullback_mode_statement),
   ("m2v_guarded_arguments_exists_statement", m2v_guarded_arguments_exists_statement),
   ("m2v_guarded_arguments_exact_statement", m2v_guarded_arguments_exact_statement)]

Overload m2v_slot_prov[local] = ``\fn s G.
  !ao pvar addr. MEM (ao,pvar,32) (m2v_promo_list fn) /\
    lookup_var ao s = SOME addr ==> FLOOKUP G ao = SOME (w2n addr,32)``

Triviality m2v_slot_phi_frame:
  ssa_form fn /\ enters_block fn u t /\
  MEM (ao,pvar,32) (m2v_promo_list fn) ==>
  FLOOKUP (entry_prov fn u G) ao = FLOOKUP G ao /\
  lookup_var ao t = lookup_var ao u
Proof
  strip_tac >> drule m2v_promo_list_inst_in_promoted_ids >> strip_tac >>
  irule bp_entered_phi_lookup_frame >> simp[] >> rpt strip_tac >>
  drule lowerDloadPtrPhiTheory.phi_prefix_member >> strip_tac >>
  `MEM phi (fn_insts fn)` by metis_tac[lookup_block_MEM, MEM_fn_insts] >>
  `phi = inst` by metis_tac[ssa_alloca_output_unique, MEM] >> gvs[]
QED

val prior_slot_tac =
  `src_ok s` by
    (qpat_x_assum `!u v. LENGTH _ <= _ /\ _ ==> _` irule >>
     goal_assum (drule_at Any) >> simp[] >>
     metis_tac[concretizeLayoutCutSafeTheory.step_inst_noninvoke_readings_le,
               concretizeLayoutCutSafeTheory.return_readings_le])

Theorem m2v_bound_slot_prov_where:
  !vs C stk PG G tn fn inst s.
    frame_reachable F vs C stk PG G tn fn inst s ==>
    o1_initial_state_ok vs /\ ^m2v_src_ok_back /\ src_ok s /\
    mem_inv (\ctx fn i s. src_ok s ==> raw_mem_ok ctx fn i s) C vs /\
    (!f. MEM f C.ctx_functions ==> wf_function f /\ fn_inst_wf f /\ ssa_form f) ==>
    m2v_slot_prov fn s G /\
    EVERY (\f. active_inst f.cf_fn f.cf_inst f.cf_state /\
                f.cf_inst.inst_opcode = INVOKE /\
                m2v_slot_prov f.cf_fn f.cf_state f.cf_prov) stk
Proof
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> fs[o1_initial_state_ok_def] >>
      `ssa_form fn` by metis_tac[lookup_function_MEM] >>
      drule_all m2v_slot_phi_frame >>
      simp[lookup_var_def])
  >> rpt gen_tac >> strip_tac >> strip_tac >| [
    prior_slot_tac,
    drule concretizeLayoutCutSafeTheory.enters_block_readings >> strip_tac >>
    `inst.inst_opcode <> INVOKE` by (strip_tac >> gvs[is_terminator_def]) >> prior_slot_tac,
    drule concretizeLayoutCutSafeTheory.enters_block_readings >>
    drule gasOracleReplayTheory.gas_setup_callee_readings >> strip_tac >> strip_tac >>
    `src_ok s` by metis_tac[arithmeticTheory.LESS_EQ_REFL],
    prior_slot_tac] >>
  qpat_x_assum `o1_initial_state_ok vs /\ _ ==> _` mp_tac >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC)) >> strip_tac
  >- (simp[] >> rpt strip_tac >>
      `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
      `MEM inst (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
      `ssa_form fn` by metis_tac[] >>
      qpat_assum `MEM (_,_,32) (m2v_promo_list _)`
        (strip_assume_tac o MATCH_MP m2v_promo_list_inst_in_promoted_ids) >>
      rename1 `alloc.inst_opcode = ALLOCA` >>
      Cases_on `MEM ao inst.inst_outputs`
      >- (`inst = alloc` by metis_tac[ssa_alloca_output_unique, MEM] >>
          `frame_reachable F vs C stk PG (step_prov PG G inst s')
             (mode_step_taint F inst s s' tn) fn inst'
             (s' with vs_inst_idx := SUC s.vs_inst_idx)` by
            metis_tac[frame_reachable_next] >>
          `EVERY wf_function C.ctx_functions` by simp[EVERY_MEM] >>
          drule_all frameRawProjectionTheory.frame_reachable_raw >>
          strip_tac >> drule m2v_raw_alloca_bridge_where >> disch_then (qspec_then `src_ok` mp_tac) >>
          impl_tac >- (simp[] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
          strip_tac >>
          `FLOOKUP s'.vs_allocas inst.inst_id = SOME (w2n addr,32)` by
            (drule_all alloca_bridge_entry >> simp[lookup_var_def]) >>
          gvs[step_prov_def, o1FrameLockstepTheory.FLOOKUP_set_prov, out_prov_def]) >>
      `lookup_var ao s' = lookup_var ao s` by
        metis_tac[step_inst_preserves_non_output] >>
      gvs[step_prov_def, o1FrameLockstepTheory.FLOOKUP_set_prov, lookup_var_def] >> metis_tac[])
  >- (simp[] >> rpt strip_tac >>
      `MEM fn C.ctx_functions` by metis_tac[frame_reachable_functions_member] >>
      `inst_wf inst /\ ssa_form fn` by
        metis_tac[active_inst_mem_fn_insts, fn_inst_wf_MEM] >>
      `lookup_var ao s' = lookup_var ao s` by
        metis_tac[terminator_no_outputs, step_inst_preserves_non_output, MEM] >>
      drule_all m2v_slot_phi_frame >> metis_tac[])
  >- (simp[] >> rpt strip_tac
      >~ [`FLOOKUP G ao = SOME (w2n addr,32)`] >- metis_tac[] >>
      rename1 `lookup_function nm C.ctx_functions = SOME callee` >>
      `MEM callee C.ctx_functions` by metis_tac[lookup_function_MEM] >>
      `ssa_form callee` by metis_tac[] >>
      `lookup_var ao s'' = lookup_var ao cs` by
        metis_tac[m2v_slot_phi_frame] >>
      gvs[setup_callee_def, AllCaseEqs(), lookup_var_def])
  >> fs[] >> rpt strip_tac >>
  `MEM f.cf_fn C.ctx_functions` by
    (drule frame_reachable_functions_member >> simp[]) >>
  drule m2v_promo_list_inst_in_promoted_ids >> strip_tac >>
  rename1 `alloc.inst_opcode = ALLOCA` >>
  `~MEM ao f.cf_inst.inst_outputs` by
    (strip_tac >>
     `f.cf_inst = alloc` by metis_tac[active_inst_mem_fn_insts, ssa_alloca_output_unique, MEM] >>
     gvs[]) >>
  drule_all tailMergeStepTheory.bind_outputs_lookup_outside >>
  Cases_on `ret.iret_adopt_fmp` >>
  gvs[adopt_return_fmp_def, merge_callee_state_def, FLOOKUP_DRESTRICT, lookup_var_def] >>
  metis_tac[]
QED

Theorem m2v_bound_slot_prov:
  !vs C stk PG G tn fn inst s.
    frame_reachable F vs C stk PG G tn fn inst s ==>
    o1_initial_state_ok vs /\ mem_inv raw_mem_ok C vs /\
    (!f. MEM f C.ctx_functions ==> wf_function f /\ fn_inst_wf f /\ ssa_form f) ==>
    m2v_slot_prov fn s G /\
    EVERY (\f. active_inst f.cf_fn f.cf_inst f.cf_state /\
                f.cf_inst.inst_opcode = INVOKE /\
                m2v_slot_prov f.cf_fn f.cf_state f.cf_prov) stk
Proof
  rpt gen_tac >> disch_tac >>
  drule (Q.INST [`src_ok` |-> `K T:venom_state -> bool`] m2v_bound_slot_prov_where) >>
  simp[mem_inv_raw_reachable]
QED

Triviality m2v_boundary_rewrite_class:
  ^(bnorm ``^m2v_Ti fn i = i \/
    ((i.inst_opcode = MLOAD \/ i.inst_opcode = MSTORE) /\
      (^m2v_Ti fn i).inst_opcode = ASSIGN) \/
    (i.inst_opcode = RETURN /\ (^m2v_Ti fn i).inst_opcode = MSTORE)``)
Proof
  simp[m2v_rewrite_inst_supply_def] >> CASE_TAC >> simp[] >>
  PairCases_on `x` >> simp[m2v_promote_inst_supply_def, m2v_promote_inst_def] >>
  rpt (CASE_TAC >> gvs[fresh_inst_id_def])
QED

Triviality m2v_boundary_revert_rewrite:
  ^(bnorm ``(j with inst_id := (^m2v_Ti fn i).inst_id) = ^m2v_Ti fn i /\
    j.inst_opcode = REVERT ==>
    i.inst_opcode = REVERT /\ j.inst_operands = i.inst_operands``)
Proof
  strip_tac >> mp_tac m2v_boundary_rewrite_class >>
  strip_tac >> fs[instruction_component_equality]
QED

Triviality m2v_boundary_revert_read_taint_at:
  ^(bnorm ``wf_function fn /\ m2v_fresh_names_disjoint fn /\
    active_inst fn i s /\ ptr_state_ok lo G tn fn i s /\
    in_revert_forward fn s /\ j.inst_opcode = REVERT ==>
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    !off len b. MEM (off,len) (source_memory_read_ranges j t) /\
      off <= b /\ b < off + len ==> b NOTIN tg.t_mem``)
Proof
  strip_tac >> disch_then assume_tac >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `get_instruction bb s.vs_inst_idx = SOME i /\
   lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by simp[] >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t``)`
    mp_tac >> strip_tac
  >- (drule_all_then strip_assume_tac m2v_boundary_revert_rewrite >>
      `revert_forward_at bb s.vs_inst_idx` by fs[in_revert_forward_def] >>
      qpat_x_assum `revert_forward_at bb s.vs_inst_idx`
        (strip_assume_tac o REWRITE_RULE [revert_forward_at_def])
      >- (rename1 `revert_forward_pair bb s.vs_inst_idx last` >>
          `s.vs_inst_idx < last` by fs[revert_forward_pair_def] >>
          `s.vs_inst_idx <= last /\ s.vs_inst_idx <> last` by decide_tac >>
          qspecl_then [`bb`, `s.vs_inst_idx`, `last`, `s.vs_inst_idx`, `i`] mp_tac
            lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >>
          asm_rewrite_tac[] >> simp[]) >>
      rename1 `revert_forward_pair bb first s.vs_inst_idx` >>
      `first < s.vs_inst_idx` by fs[revert_forward_pair_def] >>
      sg `F` >-
        (qpat_x_assum `~(?bb i0 j0. lookup_block _ _ = SOME bb /\ _)`
           (irule o NOT_ELIM) >>
         qexistsl [`bb`, `first`, `s.vs_inst_idx`] >> simp[]) >> fs[])
  >- fs[] >>
  drule_all_then strip_assume_tac m2v_boundary_revert_rewrite >>
  rename1 `revert_forward_pair window i0 j0` >>
  `window = bb` by fs[] >> qpat_x_assum `window = bb` SUBST_ALL_TAC >>
  `i0 <= s.vs_inst_idx` by decide_tac >>
  `s.vs_inst_idx = j0` by
    (qspecl_then [`bb`, `i0`, `j0`, `s.vs_inst_idx`, `i`] mp_tac
       lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >>
     asm_rewrite_tac[] >> simp[]) >>
  gvs[resolve_block_assigns_def] >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = {}` by
    (rpt strip_tac >>
     qpat_assum `ptr_state_ok lo G tn fn i s`
       (mp_tac o Q.SPEC `op` o CONJUNCT1 o REWRITE_RULE [taint_ok_def] o
        CONJUNCT2 o REWRITE_RULE [ptr_state_ok_def]) >>
     simp[]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op t = eval_operand op s` by
    (rpt strip_tac >>
     `op_taint tn op = {}` by simp[] >>
     drule_all_then assume_tac taint_agree_operand_clean >>
     `!v. op = Var v ==> v NOTIN m2v_fresh_vars fn` by
       (qx_gen_tac `v` >> disch_then SUBST_ALL_TAC >>
        qpat_assum `!v. Var v = p \/ Var v = rds ==> _`
          (irule o Q.SPEC `v`) >>
        qpat_assum `MEM (Var v) i.inst_operands`
          (mp_tac o REWRITE_RULE [ASSUME ``i.inst_operands = [p;rds]``, MEM]) >>
        metis_tac[]) >>
     mp_tac (Q.INST [`oper` |-> `op`, `fresh` |-> `m2v_fresh_vars fn`,
                     `s` |-> `t`] m2v_eval_restricted) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  `eval_operand p t = SOME a /\ eval_operand rds t = SOME n` by
    (qpat_assum `!op. MEM op i.inst_operands ==> _` (fn eq =>
       mp_tac (Q.SPEC `p` eq) >> mp_tac (Q.SPEC `rds` eq)) >> simp[]) >>
  simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
  rpt strip_tac >>
  `b - w2n a < w2n n` by decide_tac >>
  `b - w2n a + w2n a = b` by decide_tac >>
  qpat_assum `!k. k < w2n (n:256 word) ==> _`
    (qspec_then `b - w2n (a:256 word)` mp_tac) >>
  REWRITE_TAC [ASSUME ``b - w2n (a:256 word) < w2n (n:256 word)``,
               ASSUME ``b - w2n (a:256 word) + w2n a = b``,
               ASSUME ``b IN tg.t_mem``]
QED

(* Boundary case: the source visit satisfies the stage premises and the
   pulled-back target is a REVERT inside the forwarding block. The block
   result clause has no conclusion about the incoming target memory taint. *)
Theorem m2v_boundary_revert_read_taint:
  ^(bnorm ``^m2v_hyps /\ fixed_region_reserved lo C /\
    ptr_discipline_of F o2_ptr_ok lo C vs /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    ~decode_stop G tn fn s /\ ptr_state_ok lo G tn fn i s /\
    in_revert_forward fn s /\ in_revert_forward fn' t /\ j.inst_opcode = REVERT ==>
    !off len b. MEM (off,len) (source_memory_read_ranges j t) /\
      off <= b /\ b < off + len ==> b NOTIN tg.t_mem``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  mp_tac m2v_boundary_revert_read_taint_at >> asm_rewrite_tac[]
QED

(* The boundary texts named _upto are the ones above them with the entry
   safety asked before the n-th reading, at a source state before it. *)
(* For the three whose original does not tie the bound of the pointer state to
   the one of the entry safety. *)
val m2v_cut_hyps_own = m2v_cut_hyps_at ``lo':num``;

Theorem m2v_boundary_revert_read_taint_upto:
  ^(bnorm ``^m2v_cut_hyps /\ gas_cut n vs s /\
    frame_reachable_while F ^m2v_Q vs C stk PG G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    ~decode_stop G tn fn s /\ ptr_state_ok lo G tn fn i s /\
    in_revert_forward fn s /\ in_revert_forward fn' t /\ j.inst_opcode = REVERT ==>
    !off len b. MEM (off,len) (source_memory_read_ranges j t) /\
      off <= b /\ b < off + len ==> b NOTIN tg.t_mem``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member,
              o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  mp_tac m2v_boundary_revert_read_taint_at >> asm_rewrite_tac[]
QED

Theorem m2v_boundary_promoted_assign:
  ^(bnorm ``(i.inst_opcode = MSTORE \/ i.inst_opcode = MLOAD) /\
    (^m2v_Ti fn i).inst_opcode = ASSIGN /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t ==>
    ptr_state_ok lo G' tg fn' j t``)
Proof
  strip_tac >> gvs[] >>
  `j.inst_opcode = ASSIGN` by
    (qpat_assum `(j with inst_id := _) = _`
       (mp_tac o Q.AP_TERM `\u:instruction. u.inst_opcode`) >> simp[]) >>
  simp[ptr_state_ok_def, lowerDloadPtrTerminalTheory.dload_terminal_assign_access,
       lowerDloadPtrTerminalTheory.dload_terminal_assign_taint]
QED

Triviality m2v_boundary_slot_store:
  j.inst_opcode = MSTORE /\ j.inst_operands = [Var ao; Var pvar] /\
  op_taint tg (Var ao) = {} /\
  (!a. lookup_var ao t = SOME a ==> FLOOKUP G' ao = SOME (w2n a,32)) ==>
  ptr_state_ok lo G' tg fn' j t
Proof
  strip_tac >>
  simp[ptr_state_ok_def, access_ok_def, taint_ok_def, source_memory_read_ranges_def,
       source_memory_write_ranges_def, memLocDefsTheory.mem_write_ops_def,
       fixed_source_write_range_def, eval_operand_def] >>
  Cases_on `lookup_var ao t` >> Cases_on `lookup_var pvar t` >>
  simp[] >> rpt strip_tac >> gvs[] >> metis_tac[]
QED

Theorem m2v_boundary_inserted_store_upto:
  ^(bnorm ``^m2v_cut_hyps_own /\ gas_cut n vs s /\
    i.inst_opcode = RETURN /\ (^m2v_Ti fn i).inst_opcode = MSTORE /\
    frame_reachable F vs C stk PG G tn fn i s /\
    ptr_state_ok lo G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    j.inst_opcode = MSTORE ==> ptr_state_ok lo G' tg fn' j t``)
Proof
  strip_tac >> gvs[] >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member,
      o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  `m2v_slot_prov fn s G` by
    (drule (Q.INST [`src_ok` |-> `gas_cut n vs`] m2v_bound_slot_prov_where) >>
     disch_then (qspecl_then [`vs`, `n`] mp_tac) >>
     impl_tac >- (fs[o2ConcretizeCutScratchTheory.o2_safe_cut_def, mem_inv_raw_reachable] >>
       metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono, m2v_row8_source_facts]) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  qabbrev_tac `store = ^(bnorm ``^m2v_Ti fn i``)` >>
  `?ao pvar szop. MEM (ao,pvar,32) (m2v_promo_list fn) /\
    i.inst_operands = [Var ao;szop] /\
    j.inst_operands = [Var ao;Var pvar]` by
    (Cases_on `FIND (\(ao,pvar,sz). MEM (Var ao) i.inst_operands) (m2v_promo_list fn)` >>
     fs[Abbr `store`, m2v_rewrite_inst_supply_def] >> PairCases_on `x` >> gvs[] >>
     `MEM (x0,x1,x2) (m2v_promo_list fn)` by metis_tac[FIND_MEM] >>
     `MEM (Var x0) i.inst_operands` by (drule FIND_P >> simp[]) >>
     `m2v_promote_inst x1 x0 x2 i <> [i]` by
       (strip_tac >> fs[m2v_promote_inst_supply_def]) >>
     drule_all_then strip_assume_tac mem2varBlockSimHelpersTheory.m2v_promote_return_format >>
     `32 <= x2` by
       (fs[EVERY_MEM] >> metis_tac[mem2varBlockSimHelpersTheory.m2v_promo_sizes_bounded_MEM]) >>
     `x2 = 32` by decide_tac >>
     gvs[m2v_promote_inst_supply_def, fresh_inst_id_def, instruction_component_equality] >>
     metis_tac[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `ao NOTIN m2v_fresh_vars fn /\ op_taint tn (Var ao) = {}` by
    (gvs[ptr_state_ok_def, taint_ok_def] >> metis_tac[]) >>
  `lookup_var ao s = lookup_var ao t` by
    (drule_then (qspec_then `Var ao` mp_tac) taint_agree_operand_clean >>
     simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]) >>
  irule m2v_boundary_slot_store >> simp[] >> metis_tac[SUBSET_EMPTY]
QED

Theorem m2v_boundary_inserted_store:
  ^(bnorm ``^m2v_hyps /\
    i.inst_opcode = RETURN /\ (^m2v_Ti fn i).inst_opcode = MSTORE /\
    frame_reachable F vs C stk PG G tn fn i s /\
    ptr_state_ok lo G tn fn i s /\
    ^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t /\
    j.inst_opcode = MSTORE ==> ptr_state_ok lo G' tg fn' j t``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src_inv_of F _ _ _ _` (qx_choose_then `lo'` assume_tac o
    REWRITE_RULE [o2ConcretizeCutScratchTheory.o2_safe_cut_whole]) >>
  match_mp_tac (Q.INST [`n` |-> `SUC (LENGTH (vs:venom_state).vs_gas_readings)`]
    m2v_boundary_inserted_store_upto) >>
  asm_rewrite_tac[o1SafeUptoTheory.gas_cut_whole]
QED

Theorem m2v_boundary_kept_access:
  i.inst_opcode = j.inst_opcode /\ i.inst_operands = j.inst_operands /\
  source_memory_read_ranges j t = source_memory_read_ranges i s /\
  source_memory_write_ranges j t = source_memory_write_ranges i s /\
  mem_read_ops j = mem_read_ops i /\ mem_write_ops j = mem_write_ops i /\
  (!v. MEM (Var v) i.inst_operands ==> FLOOKUP G' v = FLOOKUP G v) /\
  (!u w. (i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
    i.inst_operands = [Var u; Var w] /\ (u IN FDOM G \/ w IN FDOM G) ==>
    eval_operand (Var u) t = eval_operand (Var u) s /\
    eval_operand (Var w) t = eval_operand (Var w) s) /\
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\
  access_ok lo G fn i s ==> access_ok lo G' fn' j t
Proof
  strip_tac >>
  `!ops. (mem_read_ops i = SOME ops \/ mem_write_ops i = SOME ops) ==>
    op_prov G' ops.iao_ofst = op_prov G ops.iao_ofst` by
    (rpt strip_tac >> Cases_on `ops.iao_ofst` >> simp[op_prov_def] >>
     metis_tac[ld_descriptor_offset_operand]) >>
  `!v. MEM (Var v) i.inst_operands ==> (v IN FDOM G' <=> v IN FDOM G)` by
    (gen_tac >> strip_tac >>
     Cases_on `FLOOKUP G v = NONE` >> metis_tac[flookup_thm]) >>
  fs[access_ok_def] >> conj_tac
  >- (strip_tac >> `~in_revert_forward fn s` by metis_tac[] >>
      qpat_assum `~in_revert_forward fn s ==> _` (mp_tac o UNDISCH) >>
      strip_tac >> conj_tac >> rpt gen_tac >>
      disch_then (map_every assume_tac o CONJUNCTS)
      >- (qpat_assum `!off len. MEM _ (source_memory_write_ranges i s) /\ _ ==> _`
            (qspecl_then [`off`, `len`] mp_tac) >>
          impl_tac >- metis_tac[] >> strip_tac >>
          `FLOOKUP G' v = FLOOKUP G v` by
            (`MEM (Var v) i.inst_operands` by metis_tac[ld_descriptor_offset_operand] >>
             metis_tac[]) >>
          metis_tac[])
      >> qpat_assum `!off len. MEM _ (source_memory_read_ranges i s) /\ _ ==> _`
           (qspecl_then [`off`, `len`] mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >>
      `FLOOKUP G' v = FLOOKUP G v` by
            (`MEM (Var v) i.inst_operands` by metis_tac[ld_descriptor_offset_operand] >>
             metis_tac[]) >> metis_tac[])
  >> rpt strip_tac >>
  `MEM (Var u) i.inst_operands /\ MEM (Var w) i.inst_operands` by simp[] >>
  qpat_assum `!u w. _ ==> ?b sz x y. _` (qspecl_then [`u`, `w`] mp_tac) >>
  impl_tac >- metis_tac[] >> strip_tac >> metis_tac[]
QED

Theorem m2v_boundary_kept_access_from_pair_general:
  ^(bnorm ``^(rhs (concl (SIMP_CONV bool_ss []
      (subst [``src_inv_of F o2_ptr_ok D C vs`` |-> ``T``] m2v_hyps)))) /\ ~in_revert_forward fn s /\ ptr_state_ok lo G tn fn i s /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) ==>
    source_memory_read_ranges i t = source_memory_read_ranges i s /\
    access_ok lo G' fn' i t``)
Proof
  strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn i s /\ MEM fn C.ctx_functions` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,
      frame_reachable_functions_member] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `MEM i (fn_insts fn)` by metis_tac[active_inst_mem_fn_insts] >>
  `dretDesugarDefs$no_dret fn` by
    (qpat_assum `o1_ctx_shape_at ShapeO2 C`
       (mp_tac o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE [o1_ctx_shape_at_def, EVERY_MEM]) >>
     disch_then (qspec_then `fn` mp_tac) >> simp[o1_fn_shape_at_def]) >>
  `i.inst_opcode <> DRET` by metis_tac[dretDesugarDefsTheory.no_dret_def] >>
  fs[ptr_state_ok_def] >>
  qabbrev_tac `tr = ^(bnorm ``^m2v_project fn t``)` >>
  `!op. MEM op i.inst_operands ==> eval_operand op tr = eval_operand op t` by
    (rpt strip_tac >> simp[Abbr `tr`] >> irule m2v_eval_restricted >> metis_tac[]) >>
  `!op. MEM op i.inst_operands /\ op_taint tn op = {} ==>
    eval_operand op t = eval_operand op s` by
    metis_tac[taint_agree_operand_clean] >>
  `!op. MEM op i.inst_operands /\
    ~MEM i.inst_opcode [ASSIGN; MUL; SHL; SHR; SAR; MSTORE; SSTORE; TSTORE; ISTORE] ==>
    eval_operand op t = eval_operand op s` by
    (rpt strip_tac >> first_x_assum irule >> simp[] >>
     qpat_assum `taint_ok fn tn i s` (mp_tac o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >>
     disch_then (qspec_then `op` mp_tac) >> fs[MEM] >> metis_tac[]) >>
  `!u w. (i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
    i.inst_operands = [Var u; Var w] /\ (u IN FDOM G \/ w IN FDOM G) ==>
    eval_operand (Var u) t = eval_operand (Var u) s /\
    eval_operand (Var w) t = eval_operand (Var w) s` by
    (rpt gen_tac >> strip_tac >> conj_tac >>
     qpat_assum `!op. MEM op i.inst_operands /\ ~MEM i.inst_opcode _ ==> _` irule >>
     fs[MEM]) >>
  `source_memory_read_ranges i t = source_memory_read_ranges i s` by
    (Cases_on `MEM i.inst_opcode [MLOAD; ILOAD; MCOPY; DRET; RETURN; REVERT;
                                  SHA3; LOG; CALL; STATICCALL; DELEGATECALL; CREATE; CREATE2]`
     >- (irule o1ContractCfgNormTheory.supply_read_ranges_cong >> rpt strip_tac >>
         first_x_assum irule >> simp[MEM] >> fs[MEM]) >>
     simp[o1FrameLockstepTheory.read_ranges_other]) >>
  `source_memory_write_ranges i tr = source_memory_write_ranges i s` by
    metis_tac[taint_agree_write_ranges] >>
  `source_memory_write_ranges i tr = source_memory_write_ranges i t` by
    (irule o1ContractCfgNormTheory.supply_write_ranges_cong >> simp[Abbr `tr`] >>
     metis_tac[m2v_eval_restricted]) >>
  simp[] >>
  irule m2v_boundary_kept_access >>
  qexistsl_tac [`G`, `fn`, `i`, `s`] >> simp[] >> rpt conj_tac >>
  metis_tac[MEM]
QED

Theorem m2v_boundary_kept_access_from_pair:
  ^(bnorm ``^m2v_hyps /\ ~in_revert_forward fn s /\ ptr_state_ok lo G tn fn i s /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) ==>
    source_memory_read_ranges i t = source_memory_read_ranges i s /\
    access_ok lo G' fn' i t``)
Proof
  strip_tac >>
  mp_tac m2v_boundary_kept_access_from_pair_general >> asm_rewrite_tac[]
QED

Theorem m2v_boundary_kept_state_upto:
  ^(bnorm ``^m2v_cut_hyps_own /\ ptr_run_where (gas_cut n vs) F lo C vs /\
    gas_cut n vs s /\
    ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\ ptr_state_ok lo G tn fn i s /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) ==>
    ptr_state_ok lo G' tg fn' i t``)
Proof
  strip_tac >>
  mp_tac m2v_boundary_kept_access_from_pair_general >> asm_rewrite_tac[] >> strip_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `active_inst fn i s /\ MEM fn C.ctx_functions` by
    metis_tac[o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active,
      frame_reachable_functions_member] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  `MEM i (fn_insts fn) /\ ALL_DISTINCT (fn_labels fn)` by
    metis_tac[active_inst_mem_fn_insts, wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `!op. MEM op i.inst_operands ==> op_taint tg op SUBSET op_taint tn op` by
    (rpt strip_tac >> Cases_on `op` >> fs[op_taint_def] >> metis_tac[]) >>
  `!op. MEM op i.inst_operands /\ op_taint tn op = {} ==>
    eval_operand op s = eval_operand op t` by
    (rpt strip_tac >> drule_all_then mp_tac taint_agree_operand_clean >>
     disch_then (fn th => ONCE_REWRITE_TAC [th]) >>
     irule m2v_eval_restricted >> metis_tac[]) >>
  fs[ptr_state_ok_def] >>
  simp[taint_ok_def] >> conj_tac
  >- (gen_tac >> strip_tac >>
      `op_taint tn op <> {}` by
        (strip_tac >> qpat_assum `!x. MEM x i.inst_operands ==> op_taint tg x SUBSET _`
           (mp_tac o C MATCH_MP (ASSUME ``MEM (op:operand) i.inst_operands``) o Q.SPEC `op`) >>
         asm_rewrite_tac[SUBSET_EMPTY]) >>
      qpat_assum `taint_ok fn tn i s`
        (mp_tac o Q.SPEC `op` o cj 1 o REWRITE_RULE [taint_ok_def]) >>
      simp[] >> strip_tac >> gvs[] >> metis_tac[MEM, SUBSET_EMPTY]) >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rename1 `byte IN tg.t_mem` >> CCONTR_TAC >>
  `i.inst_opcode <> MSTORE` by
    (strip_tac >> fs[contextCodegenRelTheory.source_memory_read_ranges_def]) >>
  `byte < off + len` by decide_tac >>
  `vs.vs_allocas = FEMPTY` by fs[o1_initial_state_ok_def] >>
  `byte < s.vs_alloca_next \/ (ctx_has_dalloca C /\ w2n s.vs_initial_fmp <= byte)` by
    (mp_tac (INST [``src_ok:venom_state -> bool`` |-> ``gas_cut n vs``,
       ``inst:instruction`` |-> ``i:instruction``, ``i:num`` |-> ``byte:num``]
       ld_frame_reachable_access_read_byte_window_where) >>
     asm_rewrite_tac[] >> metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono]) >>
  `!v p. MEM (v,p,32) (m2v_promo_list fn) ==> ~MEM (Var v) i.inst_operands` by
    (rpt strip_tac >>
     `m2v_is_pointer_use v i` by metis_tac[m2v_promo_list_can_promote, m2v_root_use] >>
     qpat_x_assum `m2v_is_pointer_use v i` mp_tac >>
     `i.inst_opcode <> MLOAD /\ i.inst_opcode <> RETURN` by metis_tac[] >>
     simp[m2v_is_pointer_use_def]) >>
  `^(bnorm ``byte NOTIN ^m2v_promoted_bytes fn s stk``)` by
    (qspecl_then [`vs`, `C`, `stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`]
       mp_tac (Q.INST [`src_ok` |-> `gas_cut n vs`]
         o2M2vForwardKernelsScratchTheory.m2v_kept_access_excludes_promoted_where) >>
     impl_tac >- (simp[concretizeLayoutCutSafeTheory.gas_cut_readings_mono] >>
       fs[o2ConcretizeCutScratchTheory.o2_safe_cut_def, mem_inv_raw_reachable] >>
       metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono]) >>
     disch_then (qspecl_then [`off`, `len`, `byte`] mp_tac) >> simp[]) >>
  `byte IN tn.t_mem` by (fs[GSPECIFICATION, EXISTS_MEM, EVERY_MEM] >> metis_tac[]) >>
  qpat_assum `taint_ok fn tn i s`
    (mp_tac o Q.SPECL [`off`, `len`, `byte`] o cj 2 o REWRITE_RULE [taint_ok_def]) >>
  simp[] >> metis_tac[]
QED

Theorem m2v_boundary_kept_state:
  ^(bnorm ``^m2v_hyps /\ ptr_discipline_of F o2_ptr_ok lo C vs /\
    ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\ ptr_state_ok lo G tn fn i s /\
    ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) ==>
    ptr_state_ok lo G' tg fn' i t``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src_inv_of F _ _ _ _` (qx_choose_then `lo'` assume_tac o
    REWRITE_RULE [o2ConcretizeCutScratchTheory.o2_safe_cut_whole]) >>
  match_mp_tac (Q.INST [`n` |-> `SUC (LENGTH (vs:venom_state).vs_gas_readings)`]
    m2v_boundary_kept_state_upto) >>
  asm_rewrite_tac[o1SafeUptoTheory.gas_cut_whole] >>
  qpat_x_assum `ptr_discipline_of _ _ _ _ _` mp_tac >>
  rewrite_tac[ptr_discipline_of_def, o2ConcretizeCutScratchTheory.ptr_run_where_def] >>
  strip_tac >> simp[] >> rpt gen_tac >> strip_tac >>
  qpat_x_assum `!stk PG G tn fn inst s. frame_reachable_while _ _ _ _ _ _ _ _ _ _ _ ==> _`
    (fn th => pop_assum (fn reach => ACCEPT_TAC (MATCH_MP th reach)))
QED

Theorem m2v_boundary_materialized_return_upto:
  ^(bnorm ``^m2v_cut_hyps_own /\ gas_cut n vs s /\
    i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i /\
    ptr_state_ok lo G tn fn i s /\ ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) /\
    step_inst_base (^m2v_Ti fn i) t = OK te ==>
    ptr_state_ok lo G' (step_taint (^m2v_Ti fn i) t te tg) fn' i
      (te with vs_inst_idx := SUC t.vs_inst_idx)``)
Proof
  strip_tac >> drule_then assume_tac frame_reachable_while_unrestricted >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member, o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  `m2v_slot_prov fn s G` by (drule (Q.INST [`src_ok` |-> `gas_cut n vs`] m2v_bound_slot_prov_where) >>
     disch_then (qspecl_then [`vs`, `n`] mp_tac) >>
     impl_tac >- (fs[o2ConcretizeCutScratchTheory.o2_safe_cut_def, mem_inv_raw_reachable] >>
       metis_tac[concretizeLayoutCutSafeTheory.gas_cut_readings_mono, m2v_row8_source_facts]) >>
     disch_then (ACCEPT_TAC o CONJUNCT1)) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
  `MEM bb fn.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `m2v_promo_sizes_bounded fn /\ m2v_return_size_bounded fn` by fs[EVERY_MEM] >>
  drule_all_then strip_assume_tac m2v_promoted_return_operands >>
  `ao NOTIN m2v_fresh_vars fn /\ op_taint tn (Var ao) = {}` by
    (gvs[ptr_state_ok_def, taint_ok_def] >> metis_tac[]) >>
  `op_taint tg (Var ao) = {}` by metis_tac[SUBSET_EMPTY] >>
  `lookup_var ao s = lookup_var ao t` by
    (drule_then (qspec_then `Var ao` mp_tac) taint_agree_operand_clean >>
     simp[eval_operand_def, lookup_var_def, FLOOKUP_DRESTRICT]) >>
  qspecl_then [`fn`, `isup fn i`, `isup fn i`, `i`] strip_assume_tac m2v_rewrite_supply_cursor >>
  gvs[step_inst_base_opcode_eqs, exec_write2_def, eval_operand_def, AllCaseEqs()] >>
  fs[ptr_state_ok_def, access_ok_def, taint_ok_def, step_taint_def, set_var_taint_def,
     source_memory_read_ranges_def, source_memory_write_ranges_def, mem_read_ops_def,
     memory_range_of_operands_def, lookup_var_def, mstore_def, op_taint_def, DRESTRICT_UNIV] >>
  (rpt strip_tac >> gvs[eval_operand_def, lookup_var_def])
  >~ [`FLOOKUP G' ao`] >-
    (qexistsl_tac [`w2n addr`, `32`] >> simp[] >> metis_tac[]) >>
  Cases_on `op = Var ao` >> Cases_on `op = Lit value` >> gvs[]
QED

Theorem m2v_boundary_materialized_return:
  ^(bnorm ``^m2v_hyps /\ i.inst_opcode = RETURN /\ ^m2v_Ti fn i <> i /\
    ptr_state_ok lo G tn fn i s /\ ^m2v_pair vs C D stk stk' PG G tn tg fn i s t /\
    (!v. FLOOKUP G' v = if v IN m2v_fresh_vars fn then NONE else FLOOKUP G v) /\
    step_inst_base (^m2v_Ti fn i) t = OK te ==>
    ptr_state_ok lo G' (step_taint (^m2v_Ti fn i) t te tg) fn' i
      (te with vs_inst_idx := SUC t.vs_inst_idx)``)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qpat_x_assum `src_inv_of F _ _ _ _` (qx_choose_then `lo'` assume_tac o
    REWRITE_RULE [o2ConcretizeCutScratchTheory.o2_safe_cut_whole]) >>
  match_mp_tac (Q.INST [`n` |-> `SUC (LENGTH (vs:venom_state).vs_gas_readings)`]
    m2v_boundary_materialized_return_upto) >>
  asm_rewrite_tac[o1SafeUptoTheory.gas_cut_whole]
QED

Theorem m2v_boundary_run:
  ^(bnorm ``^m2v_hyps /\ fixed_region_reserved lo C /\
    ptr_discipline_of F o2_ptr_ok lo C vs ==>
    boundary_run_ok F lo vs C (^m2v_pull vs C D)``)
Proof
  strip_tac >> PURE_REWRITE_TAC [boundary_run_ok_def] >> BETA_TAC >>
  map_every qx_gen_tac [`stk`, `PG`, `G`, `tn`, `fn`, `i`, `s`,
                       `stk'`, `PG'`, `G'`, `tg`, `fn'`, `j`, `t`] >>
  disch_then (fn th => MAP_EVERY assume_tac
    [CONJUNCT1 th, CONJUNCT1 (CONJUNCT2 th), CONJUNCT2 (CONJUNCT2 th)]) >>
  qpat_x_assum `~decode_stop G tn fn s /\ _` strip_assume_tac >>
  conj_tac >| [ALL_TAC, mp_tac m2v_pull_alloc_bound >> asm_rewrite_tac[]] >> disj1_tac >>
  drule_then assume_tac frame_reachable_while_unrestricted >>
  `MEM fn C.ctx_functions /\ active_inst fn i s` by
    metis_tac[frame_reachable_functions_member, o1ContractSimplifyCfgSrcFrameTheory.scfg_frame_reachable_active] >>
  drule_all_then strip_assume_tac m2v_row8_source_facts >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  drule_all_then strip_assume_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  Cases_on `in_revert_forward fn s`
  >- (SUBGOAL_THEN ``i.inst_opcode = RETURNDATACOPY \/ i.inst_opcode = REVERT`` ASSUME_TAC
      >- (qpat_assum `in_revert_forward fn s`
           (strip_assume_tac o REWRITE_RULE [in_revert_forward_def]) >>
         metis_tac[memSafeRunTheory.revert_forward_at_opcode, optionTheory.SOME_11]) >>
      `access_ok lo G' fn' j t` by (mp_tac m2v_pull_revert_boundary_access >> asm_rewrite_tac[]) >>
      `in_revert_forward fn' t` by (mp_tac m2v_pull_revert_boundary_shape >> asm_rewrite_tac[] >> simp[]) >>
      `j.inst_opcode = i.inst_opcode /\ j.inst_operands = i.inst_operands` by
        gvs[m2v_supply_keeps_other_opcodes, instruction_component_equality] >>
      `!op. MEM op j.inst_operands ==> op_taint tg op = {}` by
        (drule_all_then strip_assume_tac m2v_inst_names_not_fresh >>
         gvs[ptr_state_ok_def] >> rpt strip_tac >> Cases_on `op` >> simp[op_taint_def] >>
         rename1 `MEM (Var v) i.inst_operands` >>
         `op_taint tn (Var v) = {}` by
           (qpat_assum `taint_ok fn tn i s`
              (mp_tac o Q.SPEC `Var v` o CONJUNCT1 o REWRITE_RULE [taint_ok_def]) >> simp[]) >>
         fs[op_taint_def] >> metis_tac[SUBSET_EMPTY]) >>
      simp[ptr_state_ok_def, taint_ok_def] >> conj_tac
      >- (qx_gen_tac `op` >> Cases_on `MEM op i.inst_operands` >> fs[] >>
          qpat_assum `!x. MEM x _ ==> op_taint tg x = {}` (mp_tac o Q.SPEC `op`) >> fs[]) >>
      Cases_on `i.inst_opcode = REVERT`
      >- (mp_tac m2v_boundary_revert_read_taint >> asm_rewrite_tac[] >> metis_tac[arithmeticTheory.ADD_COMM]) >>
      fs[source_memory_read_ranges_def]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (mp_tac m2v_pull_assign_ptr_state >> asm_rewrite_tac[]) >>
  `~(^(bnorm ``^m2v_rf C D stk stk' tn tg fn s t``))` by
    (strip_tac >> gvs[in_revert_forward_def, revert_forward_at_def] >>
     `s.vs_inst_idx <> j0` by (strip_tac >> gvs[] >> metis_tac[]) >>
     `s.vs_inst_idx < j0` by decide_tac >> fs[revert_forward_pair_def] >>
     qpat_assum `!k inst. _ ==> inst.inst_opcode = ASSIGN`
       (mp_tac o Q.SPECL [`s.vs_inst_idx`, `i`]) >> simp[]) >>
  qspecl_then [`fn`, `i`] (DISJ_CASES_THEN2 ASSUME_TAC (DISJ_CASES_THEN (CONJUNCTS_THEN ASSUME_TAC)))
    (Q.GENL [`fn`, `i`] m2v_boundary_rewrite_class)
  >- (qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t``)`
        mp_tac >> asm_rewrite_tac[] >> strip_tac >>
      `j = i` by fs[instruction_component_equality] >> mp_tac m2v_boundary_kept_state >> fs[] >> metis_tac[])
  >- (qpat_x_assum `i.inst_opcode = MLOAD \/ i.inst_opcode = MSTORE`
        (assume_tac o ONCE_REWRITE_RULE [DISJ_COMM]) >>
      mp_tac m2v_boundary_promoted_assign >> asm_rewrite_tac[]) >>
  Cases_on `j.inst_opcode = MSTORE`
  >- (mp_tac m2v_boundary_inserted_store >> asm_rewrite_tac[]) >>
  qpat_x_assum `^(bnorm ``^m2v_pull vs C D stk PG G tn fn i s stk' PG' G' tg fn' j t``)`
    mp_tac >> asm_rewrite_tac[] >> strip_tac
  >- (qpat_assum `(j with inst_id := _) = _`
        (mp_tac o Q.AP_TERM `\u:instruction. u.inst_opcode`) >> simp[]) >>
  rename1 `step_inst_base _ t0 = OK te` >>
  rename1 `tg = step_taint _ t0 te tg0` >>
  mp_tac (Q.INST [`t` |-> `t0`, `tg` |-> `tg0`, `te` |-> `te`]
    m2v_boundary_materialized_return) >>
  asm_rewrite_tac[] >> fs[] >> metis_tac[]
QED

val m2v_stage_rel_inst =
  [param "A" |-> ``^m2v_pair vs C D``, param "FR" |-> m2v_FR,
   param "TR" |-> m2v_TR]

val m2v_stage_rel_eqs =
  let
    val hs = strip_conj (fst (dest_imp
      (subst m2v_stage_rel_inst (concl dse_round_skeleton_m2v_instance))))
  in
    map (fn h => let val (l,r) = dest_eq h in l |-> r end)
      (List.take (List.drop (hs,1),4))
  end

val m2v_stage_skeleton =
  CONV_RULE (REDEPTH_CONV BETA_CONV)
    (INST m2v_stage_rel_eqs (INST m2v_stage_rel_inst dse_round_skeleton_m2v_instance))

fun m2v_stage_block_clause th =
  SIMP_RULE bool_ss [] (CONV_RULE (REDEPTH_CONV BETA_CONV)
    (INST [param "BlockRel" |-> m2v_block_rel] th))

Triviality m2v_stage_exception_block:
  ^(m2v_obligation 5)
Proof
  strip_tac >>
  rpt gen_tac >> disch_then (map_every assume_tac o CONJUNCTS) >>
  rpt (qpat_x_assum `_ /\ _` strip_assume_tac) >>
  qpat_x_assum `decode_stop _ _ _ _ \/ _` strip_assume_tac
  >| [mp_tac (m2v_stage_block_clause m2v_decode_stop_block_clause),
      mp_tac (m2v_stage_block_clause m2v_revert_forward_block_clause),
      mp_tac (m2v_stage_block_clause m2v_promoted_return_block_clause)] >>
  (impl_tac >- asm_rewrite_tac[]) >>
  disch_then (qspecl_then [`fuel`, `stk`, `stk'`, `PG`, `G`, `tn`,
                            `tg`, `fn`, `bb`, `inst`, `s`, `t`] mp_tac) >>
  asm_rewrite_tac[]
QED

Triviality m2v_stage_run_blocks:
  ^(bnorm ``^m2v_hyps ==>
    ^(List.last (strip_conj (snd (dest_imp (concl m2v_stage_skeleton)))))``)
Proof
  disch_then (mk_asm "stage") >>
  asm "stage" (fn hyps => assume_tac
    (MP (MP (m2v_at_false m2v_invoke_clause)
      (MP (m2v_at_false m2v_prefix_call_entry_mode) hyps)) hyps)) >>
  asm "stage" (fn hyps => map_every assume_tac
    (map (fn row => MP row hyps)
      (CONJUNCTS (m2v_at_false m2v_relation_shapes) @
       [m2v_step_clause, m2v_stage_exception_block] @
       CONJUNCTS (m2v_at_false m2v_coherence) @ [m2v_decode_stop_coherence]))) >>
  asm "stage" strip_assume_tac >>
  mp_tac m2v_stage_skeleton >>
  impl_tac >- asm_rewrite_tac[] >>
  disch_then (ACCEPT_TAC o List.last o CONJUNCTS)
QED

Theorem m2v_stage_context_result:
  ^(bnorm ``^m2v_hyps ==>
    !fuel. terminates (run_context fuel C vs) ==>
      ^m2v_TR (run_context fuel C vs) (run_context fuel C' vs)``)
Proof
  disch_then (fn hyps =>
    let
      val lift = CONV_RULE (REDEPTH_CONV BETA_CONV)
        (INST m2v_stage_rel_eqs
          (INST ([param "Tf" |-> m2v_Tf] @ m2v_stage_rel_inst)
            dse_round_context_lift_gen))
    in
      match_mp_tac lift >> assume_tac hyps >>
      assume_tac (MP m2v_stage_run_blocks hyps) >>
      assume_tac (MP m2v_entry_clause hyps) >>
      asm_rewrite_tac[m2v_supply_first_label] >>
      fs[]
    end)
QED

(* This and m2v_gas_prefix_in before the n-th reading.  Both take the entry
   safety, so the cut form takes it before the reading. *)
Theorem m2v_runs_agree_upto:
  ^(bnorm ``^m2v_cut_hyps ==> runs_agree_upto D n C C' vs``)
Proof
  cheat
QED
