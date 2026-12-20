Theory o2DseAccessSupplier
Ancestors
  loadElimBPWriteHistory[qualified,ignore_grammar]
  o2DseOneStore o2PtrProvenance o2PtrRow o2PtrRunDriver o2PassContract
  frameExecutionHistory basePtrProofs basePtrDefs ptrDiscipline
  o1PassContract contextCodegenRel venomState venomInst finite_map words
  cfgDefs venomExecSemantics venomWf unitMemInv list
  bpJoinSSAOrbit basePtrConvergence basePtrConvergenceTransfer concretizeAnalysisScan arithmetic
  deadStoreElimDefs memLocDefs dfgDefs relation venomEffects
  concretizeMemLocDefs concretizePtrKillProbe concretizePtrProtectedPrefix
  lowerDloadDescriptorObservation
  o1LowerDloadJointInternalEffects
  frameOriginHistory frameCfgBoundary frameHistoryInstructions
  deadStoreElimLiveness venomExecProofs venomWfProps rich_list
  frameHistoryCfg venomInstProofs

val dse_mstore_provenance_at_o2_cut = ``
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of o2_ptr_ok D C vs /\ fixed_region_reserved lo C /\
  ptr_discipline_of o2_ptr_ok lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ IS_SOME (eval_operand value s) /\
  bp_ptr_sound_at h origins bp s /\ origins v = SOME i /\
  dse_root_region h s (SOME i) aid b sz /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) ==>
  FLOOKUP G v = SOME (b,sz)``;

val dse_mstore_fixed_offset_at_o2_cut = ``
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of o2_ptr_ok D C vs /\ fixed_region_reserved lo C /\
  ptr_discipline_of o2_ptr_ok lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ IS_SOME (eval_operand value s) /\
  bp_ptr_sound_at h origins bp s /\ origins v = SOME i /\
  dse_root_region h s (SOME i) aid b sz /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME k)) ==>
  w2n a = b + k``;

val dse_mstore_fixed_offset_assuming_provenance_trial = ``
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of o2_ptr_ok D C vs /\ fixed_region_reserved lo C /\
  ptr_discipline_of o2_ptr_ok lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ IS_SOME (eval_operand value s) /\
  bp_ptr_sound_at h origins bp s /\ origins v = SOME i /\
  dse_root_region h s (SOME i) aid b sz /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) (SOME k)) /\
  FLOOKUP G v = SOME (b,sz) ==>
  w2n a = b + k``;

val dse_dalloca_origin_provenance_at_o2_cut = ``
  frame_history vs C stk PG G tn fn inst s hs h /\
  mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  origins_at 0 = K NONE /\
  (!j old pre current post x.
    SUC j < LENGTH h /\ EL j h = (old,pre) /\ EL (SUC j) h = (current,post) ==>
    origins_at (SUC j) x =
      if is_terminator old.inst_opcode then
        case lookup_block post.vs_current_bb fn.fn_blocks of
          NONE => origins_at j x
        | SOME bb =>
            case FIND (\phi. MEM x phi.inst_outputs)
                       (TAKE (phi_prefix_length bb.bb_instructions) bb.bb_instructions) of
              NONE => origins_at j x
            | SOME phi =>
                case OPTION_BIND post.vs_prev_bb (\lbl. resolve_phi lbl phi.inst_operands) of
                  SOME (Var src) => origins_at j src
                | _ => NONE
      else if old.inst_opcode = INVOKE then
        if MEM x old.inst_outputs then NONE else origins_at j x
      else bp_inst_origins j bp old (origins_at j) x) /\
  origins_at (PRE (LENGTH h)) v = SOME i /\
  dse_root_region h s (SOME i) aid b sz ==>
  FLOOKUP G v = SOME (b,sz)``;

Theorem dse_mstore_address_nat:
  a = (n2w (b + k):bytes32) /\ b <= w2n a /\
  b < dimword (:256) /\ k < dimword (:256) ==> w2n a = b + k
Proof
  strip_tac >>
  `w2n a = (b + k) MOD dimword (:256)` by simp[] >>
  `b + k < dimword (:256)` by
    (CCONTR_TAC >>
     `(b + k) MOD dimword (:256) = b + k - dimword (:256)` by
       (irule arithmeticTheory.MOD_UNIQUE >> qexists_tac `1` >>
        simp[] >> decide_tac) >>
     decide_tac) >>
  fs[arithmeticTheory.LESS_MOD]
QED

Theorem dse_mstore_fixed_offset_with_analyzed_provenance:
  dead_wf D /\ o1_ctx_shape_at ShapeO2 C /\ o1_run_state_ok vs /\
  src_inv_of o2_ptr_ok D C vs /\ fixed_region_reserved lo C /\
  ptr_discipline_of o2_ptr_ok lo C vs /\
  frame_history vs C stk PG G tn fn inst s hs h /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ IS_SOME (eval_operand value s) /\
  ssa_form fn /\
  bp_ptr_sound_at h origins (bp_analyze (cfg_analyze fn) fn) s /\ origins v = SOME i /\
  dse_root_region h s (SOME i) aid b sz /\
  bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) =
    SOME (Ptr (Allocation aid) (SOME k)) /\
  FLOOKUP G v = SOME (b,sz) ==>
  w2n a = b + k
Proof
  strip_tac >> qabbrev_tac `bp = bp_analyze (cfg_analyze fn) fn` >>
  `lookup_var v s = SOME a` by fs[eval_operand_def] >>
  `bp_get_ptrs bp v = [Ptr (Allocation aid) (SOME k)]` by
    (qpat_x_assum `bp_ptr_from_op _ _ = _` mp_tac >>
     Cases_on `bp_get_ptrs bp v` >> simp[bp_ptr_from_op_def] >>
     rename1 `bp_get_ptrs bp v = p::ps` >> Cases_on `ps` >> simp[]) >>
  `?c. bp_root_base h s (SOME i) aid c /\ a = n2w (c + k)` by
    (qpat_x_assum `bp_ptr_sound_at _ _ _ _` mp_tac >>
     simp[bp_ptr_sound_at_def] >>
     disch_then (qspec_then `v` mp_tac) >> simp[ptr_matches_var_at_def]) >>
  `bp_dynamic_root_event h i aid b /\ bp_dynamic_root_event h i aid c /\
    b < dimword (:256)` by fs[dse_root_region_def, bp_root_base_def] >>
  `(n2w c:bytes32) = n2w b` by
    (qpat_x_assum `bp_dynamic_root_event h i aid c` mp_tac >>
     qpat_x_assum `bp_dynamic_root_event h i aid b` mp_tac >>
     simp[bp_dynamic_root_event_def, Excl "n2w_11"] >>
     rpt strip_tac >> gvs[Excl "n2w_11"]) >>
  `a = n2w (b + k)` by
     asm_simp_tac bool_ss [GSYM word_add_n2w] >>
  `access_ok lo G fn inst s` by
    (qpat_x_assum `ptr_discipline_of _ _ _ _` mp_tac >>
     simp[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >>
     metis_tac[]) >>
  `b <= w2n a /\ w2n a + 32 <= b + sz` by
    (Cases_on `eval_operand value s` >> fs[] >>
     drule_all dse_mstore_access_bound_from_provenance >> simp[]) >>
  `k < dimword (:256)` suffices_by metis_tac[dse_mstore_address_nat] >>
  `MEM (Ptr (Allocation aid) (SOME k))
       (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by gvs[Abbr `bp`] >>
  drule_all loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word >> simp[]
QED

(* The old entry and the killing MSTORE each have their own history witness. *)
val dse_dynamic_mstore_kill_from_event_regions = ``
  old_inst.inst_opcode = MSTORE /\ new_inst.inst_opcode = MSTORE /\
  bp_get_write_location dfg bp old_inst AddrSp_Memory = loc /\
  bp_get_write_location dfg bp new_inst AddrSp_Memory = loc /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\
  dse_region_matches_history h (K (SOME old_event)) loc s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history h (K (SOME new_event)) loc s (w2n (new_addr:bytes32)) 32 ==>
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32``;

val dse_dynamic_mstore_kill_without_reallocation = ``
  new_h = old_h ++ suffix /\
  (!i b. LENGTH old_h <= SUC i /\ SUC i < LENGTH new_h ==>
    ~bp_dynamic_root_event new_h i aid b) /\
  bp_latest_dynamic_root_event old_h aid = SOME old_event /\
  bp_latest_dynamic_root_event new_h aid = SOME new_event /\
  old_inst.inst_opcode = MSTORE /\ new_inst.inst_opcode = MSTORE /\
  bp_get_write_location dfg bp old_inst AddrSp_Memory = loc /\
  bp_get_write_location dfg bp new_inst AddrSp_Memory = loc /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\
  dse_region_matches_history old_h (K (SOME old_event))
    loc old_s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history new_h (K (SOME new_event))
    loc new_s (w2n (new_addr:bytes32)) 32 ==>
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32``;

(* The added liveness case of the dynamic DSE draft. *)
Definition dse_dynamic_root_def:
  dse_dynamic_root fn (store_loc : mem_loc) =
    case store_loc.ml_alloca of
      SOME a => if allocation_is_dynamic (dfg_build_function fn) a
                then (case a of Allocation aid => SOME aid) else NONE
    | NONE => NONE
End

Definition dse_reaches_clobber_free_def:
  dse_reaches_clobber_free (cfg : cfg_analysis) (bp : bp_result) store_loc
                           (space : addr_space) fn bb inst_idx rbb k <=>
    let dfg = dfg_build_function fn in
    (rbb = bb /\ inst_idx < k /\
     (!j. inst_idx < j /\ j < k ==>
          ~dse_inst_clobbers dfg bp space store_loc
            (EL j bb.bb_instructions))) \/
    (?succ_lbl.
       (!j. inst_idx < j /\ j < LENGTH bb.bb_instructions ==>
            ~dse_inst_clobbers dfg bp space store_loc
              (EL j bb.bb_instructions)) /\
       MEM succ_lbl (cfg_succs_of cfg bb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a) /\
                  block_no_full_clobber bp space store_loc fn a)
         succ_lbl rbb.bb_label /\
       (!j. j < k ==>
            ~dse_inst_clobbers dfg bp space store_loc
              (EL j rbb.bb_instructions)))
End

Definition dse_read_reachable_def:
  dse_read_reachable (cfg : cfg_analysis) (aliases : alias_sets)
                     (bp : bp_result) store_loc (space : addr_space)
                     fn id rbb k <=>
    let dfg = dfg_build_function fn in
    (?j. k <= j /\ j < LENGTH rbb.bb_instructions /\
         (EL j rbb.bb_instructions).inst_id <> id /\
         dse_inst_reads_alias dfg aliases bp space store_loc
           (EL j rbb.bb_instructions)) \/
    (?succ_lbl bb' j.
       MEM succ_lbl (cfg_succs_of cfg rbb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a)) succ_lbl bb'.bb_label /\
       MEM bb' fn.fn_blocks /\ j < LENGTH bb'.bb_instructions /\
       (EL j bb'.bb_instructions).inst_id <> id /\
       dse_inst_reads_alias dfg aliases bp space store_loc
         (EL j bb'.bb_instructions))
End

Definition dse_block_has_unclobbered_read_except_def:
  dse_block_has_unclobbered_read_except id aliases bp space store_loc fn lbl <=>
    let dfg = dfg_build_function fn in
    ?bb j.
      MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\
      j < LENGTH bb.bb_instructions /\
      (EL j bb.bb_instructions).inst_id <> id /\
      (!k. k < j ==>
           ~dse_inst_clobbers dfg bp space store_loc
             (EL k bb.bb_instructions)) /\
      dse_inst_reads_alias dfg aliases bp space store_loc
        (EL j bb.bb_instructions)
End

Definition dse_suffix_dead_except_def:
  dse_suffix_dead_except cfg aliases bp loc id space fn bb idx <=>
    let dfg = dfg_build_function fn in
    (!j. idx <= j /\ j < LENGTH bb.bb_instructions /\
         (EL j bb.bb_instructions).inst_id <> id /\
         (!k. idx <= k /\ k < j ==>
              ~dse_inst_clobbers dfg bp space loc (EL k bb.bb_instructions)) ==>
         ~dse_inst_reads_alias dfg aliases bp space loc
            (EL j bb.bb_instructions)) /\
    ((!k. idx <= k /\ k < LENGTH bb.bb_instructions ==>
          ~dse_inst_clobbers dfg bp space loc (EL k bb.bb_instructions)) ==>
     !succ target. MEM succ (cfg_succs_of cfg bb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a) /\
            block_no_full_clobber bp space loc fn a) succ target ==>
       ~dse_block_has_unclobbered_read_except id aliases bp space loc fn
          target)
End

Definition dse_mem_def_live_with_rerun_def:
  dse_mem_def_live_with_rerun (cfg : cfg_analysis) (aliases : alias_sets)
                   (bp : bp_result) store_loc (space : addr_space)
                   fn bb inst_idx <=>
    let dfg = dfg_build_function fn in
    let id = (EL inst_idx bb.bb_instructions).inst_id in
    (?j. j > inst_idx /\ j < LENGTH bb.bb_instructions /\
         (EL j bb.bb_instructions).inst_id <> id /\
         (!k. inst_idx < k /\ k < j ==>
              ~dse_inst_clobbers dfg bp space store_loc
                (EL k bb.bb_instructions)) /\
         dse_inst_reads_alias dfg aliases bp space store_loc
           (EL j bb.bb_instructions)) \/
    (?succ_lbl target_lbl.
       (!k. inst_idx < k /\ k < LENGTH bb.bb_instructions ==>
            ~dse_inst_clobbers dfg bp space store_loc
              (EL k bb.bb_instructions)) /\
       MEM succ_lbl (cfg_succs_of cfg bb.bb_label) /\
       RTC (\a b. MEM b (cfg_succs_of cfg a) /\
                  block_no_full_clobber bp space store_loc fn a)
         succ_lbl target_lbl /\
       dse_block_has_unclobbered_read_except id aliases bp space store_loc fn
         target_lbl) \/
    (?aid rbb k.
       dse_dynamic_root fn store_loc = SOME aid /\
       MEM rbb fn.fn_blocks /\ k < LENGTH rbb.bb_instructions /\
       (EL k rbb.bb_instructions).inst_id = aid /\
       dse_reaches_clobber_free cfg bp store_loc space fn bb inst_idx rbb k /\
       dse_read_reachable cfg aliases bp store_loc space fn id rbb k)
End

(* Only a kill whose suffix can still read the old location needs coverage. *)
val dse_dynamic_mstore_kill_with_rerun_liveness = ``
  frame_history vs C old_stk old_PG old_G old_tn fn old_inst old_s old_hs old_h /\
  frame_history vs C new_stk new_PG new_G new_tn fn new_inst new_s new_hs new_h /\
  o1_ctx_shape_at ShapeO2 C /\ cfg = cfg_analyze fn /\
  new_h = old_h ++ suffix /\ old_h <> new_h /\
  MEM old_bb fn.fn_blocks /\ old_bb.bb_label = old_s.vs_current_bb /\
  MEM new_bb fn.fn_blocks /\ new_bb.bb_label = new_s.vs_current_bb /\
  dfg = dfg_build_function fn /\
  (~dse_mem_def_live_with_rerun cfg FEMPTY bp loc AddrSp_Memory
    fn old_bb old_s.vs_inst_idx) /\
  dse_read_reachable cfg FEMPTY bp loc AddrSp_Memory
    fn (EL old_s.vs_inst_idx old_bb.bb_instructions).inst_id
    new_bb new_s.vs_inst_idx /\
  (!i. LENGTH old_h <= i /\ SUC i < LENGTH new_h ==>
    ~dse_inst_clobbers dfg bp AddrSp_Memory loc (FST (EL i new_h))) /\
  bp_latest_dynamic_root_event old_h aid = SOME old_event /\
  bp_latest_dynamic_root_event new_h aid = SOME new_event /\
  old_inst.inst_opcode = MSTORE /\ new_inst.inst_opcode = MSTORE /\
  bp_get_write_location dfg bp old_inst AddrSp_Memory = loc /\
  bp_get_write_location dfg bp new_inst AddrSp_Memory = loc /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\
  dse_region_matches_history old_h (K (SOME old_event))
    loc old_s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history new_h (K (SOME new_event))
    loc new_s (w2n (new_addr:bytes32)) 32 ==>
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32``;

(* The killing store uses a PHI selected on entry to its block. *)
val dse_dynamic_mstore_phi_kill_with_rerun_liveness = ``
  frame_history vs C stk PG G tn fn new_inst new_s hs new_h /\
  o1_ctx_shape_at ShapeO2 C /\ cfg = cfg_analyze fn /\
  new_h = old_h ++ suffix /\ old_h <> new_h /\
  LAST old_h = (old_inst,old_s) /\
  MEM old_bb fn.fn_blocks /\ old_bb.bb_label = old_s.vs_current_bb /\
  MEM new_bb fn.fn_blocks /\ new_bb.bb_label = new_s.vs_current_bb /\
  dfg = dfg_build_function fn /\
  (~dse_mem_def_live_with_rerun cfg FEMPTY bp loc AddrSp_Memory
    fn old_bb old_s.vs_inst_idx) /\
  dse_read_reachable cfg FEMPTY bp loc AddrSp_Memory
    fn (EL old_s.vs_inst_idx old_bb.bb_instructions).inst_id
    new_bb new_s.vs_inst_idx /\
  (!i. LENGTH old_h <= i /\ SUC i < LENGTH new_h ==>
    ~dse_inst_clobbers dfg bp AddrSp_Memory loc (FST (EL i new_h))) /\
  bp_latest_dynamic_root_event old_h aid = SOME old_event /\
  old_inst.inst_opcode = MSTORE /\ new_inst.inst_opcode = MSTORE /\
  new_inst.inst_operands = [Var v;value] /\ eval_operand (Var v) new_s = SOME new_addr /\
  MEM phi (TAKE (phi_prefix_length new_bb.bb_instructions) new_bb.bb_instructions) /\
  phi.inst_opcode = PHI /\ bp_inst_output phi = SOME v /\
  new_s.vs_prev_bb = SOME pred /\ resolve_phi pred phi.inst_operands = SOME (Var src) /\
  bp_get_write_location dfg bp old_inst AddrSp_Memory = loc /\
  bp_get_write_location dfg bp new_inst AddrSp_Memory = loc /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\
  dse_region_matches_history old_h (K (SOME old_event))
    loc old_s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history new_h (K (SOME phi_event))
    loc new_s (w2n new_addr) 32 ==>
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32``;

val dse_dynamic_mstore_phi_kill_at_latest_event = ``
  frame_history vs C stk PG G tn fn new_inst new_s hs new_h /\
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn new_inst new_s /\
  ~decode_stop G tn fn new_s /\ ~in_revert_forward fn new_s /\
  fixed_region_reserved lo C /\ ptr_discipline_of o2_ptr_ok lo C vs /\
  mem_inv raw_mem_ok C vs /\ EVERY (o2_ptr_ok P) C.ctx_functions /\
  o1_ctx_shape_at ShapeO2 C /\ wf_ssa fn /\ cfg = cfg_analyze fn /\
  bp = bp_analyze cfg fn /\
  new_h = old_h ++ suffix /\ old_h <> new_h /\
  LAST old_h = (old_inst,old_s) /\
  MEM old_bb fn.fn_blocks /\ old_bb.bb_label = old_s.vs_current_bb /\
  MEM new_bb fn.fn_blocks /\ new_bb.bb_label = new_s.vs_current_bb /\
  dfg = dfg_build_function fn /\
  (~dse_mem_def_live_with_rerun cfg FEMPTY bp loc AddrSp_Memory
    fn old_bb old_s.vs_inst_idx) /\
  dse_read_reachable cfg FEMPTY bp loc AddrSp_Memory
    fn (EL old_s.vs_inst_idx old_bb.bb_instructions).inst_id
    new_bb new_s.vs_inst_idx /\
  (!i. LENGTH old_h <= i /\ SUC i < LENGTH new_h ==>
    ~dse_inst_clobbers dfg bp AddrSp_Memory loc (FST (EL i new_h))) /\
  bp_latest_dynamic_root_event old_h aid = SOME old_event /\
  old_inst.inst_opcode = MSTORE /\ new_inst.inst_opcode = MSTORE /\
  new_inst.inst_operands = [Var v;value] /\ eval_operand (Var v) new_s = SOME new_addr /\
  IS_SOME (eval_operand value new_s) /\
  MEM phi (TAKE (phi_prefix_length new_bb.bb_instructions) new_bb.bb_instructions) /\
  phi.inst_opcode = PHI /\ bp_inst_output phi = SOME v /\
  bp_get_write_location dfg bp old_inst AddrSp_Memory = loc /\
  bp_get_write_location dfg bp new_inst AddrSp_Memory = loc /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\
  dse_region_matches_history old_h (K (SOME old_event))
    loc old_s (w2n (old_addr:bytes32)) 32 ==>
  (?new_event. bp_latest_dynamic_root_event new_h aid = SOME new_event /\
    dse_region_matches_history new_h (K (SOME new_event))
      loc new_s (w2n new_addr) 32) /\
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32``;

Theorem dse_mstore_allocated_write_tracks_address[local]:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  bp_get_write_location dfg bp inst AddrSp_Memory = loc /\
  loc.ml_alloca = SOME (Allocation aid) ==>
  bp_get_ptrs bp v = [Ptr (Allocation aid) loc.ml_offset] /\
  ~bp_may_include_untracked_root dfg bp [] v
Proof
  strip_tac >>
  qpat_x_assum `bp_get_write_location _ _ _ _ = loc` mp_tac >>
  simp[bp_get_write_location_def, is_raw_fmp_opcode_def,
       write_effects_def, mem_write_ops_def] >>
  strip_tac >>
  gvs[bp_segment_from_ops_def, bp_ptr_from_op_def, AllCaseEqs()]
QED

Theorem dse_allocated_clobber_write_descriptor:
  dse_inst_clobbers dfg bp AddrSp_Memory loc inst /\
  loc.ml_alloca = SOME (Allocation aid) /\
  loc.ml_offset = SOME k /\ loc.ml_size = SOME m /\ 0 < m ==>
  ?ops v off len.
    mem_write_ops inst = SOME ops /\ ops.iao_ofst = Var v /\
    inst_write_size inst = SOME len /\
    bp_get_ptrs bp v = [Ptr (Allocation aid) (SOME off)] /\
    ~bp_may_include_untracked_root dfg bp [] v /\
    off <= k /\ k + m <= off + len
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  qpat_x_assum `dse_inst_clobbers _ _ _ _ _` mp_tac >>
  simp[dse_inst_clobbers_def, completely_contains_def, bp_get_write_location_def] >>
  rpt IF_CASES_TAC >>
  gvs[ml_empty_def, ml_undefined_def] >>
  Cases_on `mem_write_ops inst` >> simp[ml_undefined_def, inst_write_size_def] >>
  Cases_on `x.iao_ofst` >>
  simp[bp_segment_from_ops_def, bp_ptr_from_op_def, ml_undefined_def] >>
  Cases_on `bp_get_ptrs bp s` >> simp[] >>
  Cases_on `t` >> simp[] >>
  Cases_on `h` >>
  Cases_on `bp_may_include_untracked_root dfg bp [] s` >>
  simp[ml_is_fixed_def] >>
  Cases_on `o'` >> simp[] >>
  Cases_on `x.iao_size` >> simp[] >>
  rename1 `x.iao_size = SOME size_op` >>
  Cases_on `size_op` >> simp[] >>
  rpt strip_tac >> gvs[ADD_COMM] >> metis_tac[]
QED

Theorem dse_dynamic_clobber_at_tracked_cut[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_offset = SOME k /\ loc.ml_size = SOME m /\ 0 < m /\
  dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst /\
  step_inst_base inst s = OK post /\ access_ok lo G fn inst s /\
  ~in_revert_forward fn s ==>
  ?i b off len.
    bp_latest_dynamic_root_event h aid = SOME i /\
    bp_dynamic_root_event h i aid b /\ b < dimword (:256) /\
    MEM (b + off,len) (source_memory_write_ranges inst s) /\
    off <= k /\ k + m <= off + len
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >> gvs[] >>
  `loc.ml_alloca = SOME (Allocation aid) /\ allocation_is_dynamic (dfg_build_function fn) (Allocation aid)` by
    (qpat_x_assum `dse_dynamic_root _ _ = SOME _` mp_tac >>
     Cases_on `loc.ml_alloca` >> simp[dse_dynamic_root_def] >>
     Cases_on `x` >> simp[AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
  pop_assum strip_assume_tac >>
  drule_all dse_allocated_clobber_write_descriptor >> strip_tac >>
  `MEM (Var v) inst.inst_operands /\ inst.inst_opcode <> PHI` by
    metis_tac[ld_descriptor_offset_operand, MEM] >>
  pop_assum strip_assume_tac >>
  drule_all ptr_successful_literal_write_ready >> strip_tac >>
  `?a. eval_operand (Var v) s = SOME a` by
    (`IS_SOME (eval_operands inst.inst_operands s)` by simp[] >>
     pop_assum mp_tac >>
     simp[ld_eval_operands_defined, EVERY_MEM] >>
     disch_then (qspec_then `Var v` mp_tac) >>
     Cases_on `eval_operand (Var v) s` >> simp[]) >>
  pop_assum strip_assume_tac >>
  `lookup_var v s = SOME a` by fs[eval_operand_def] >>
  `MEM (w2n a,len) (source_memory_write_ranges inst s)` by
    metis_tac[ptr_ready_literal_write_range] >>
  drule_all (SRULE [] (Q.INST [`bp` |-> `bp_analyze (cfg_analyze fn) fn`, `dfg` |-> `dfg_build_function fn`]
    bp_latest_dalloca_provenance_at_tracked_use)) >>
  simp[] >> strip_tac >>
  `b <= w2n a` by
    (qpat_assum `access_ok _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [access_ok_def]) >>
     `len <> 0` by decide_tac >>
     qpat_x_assum `~in_revert_forward _ _ ==> _` mp_tac >>
     simp[] >> strip_tac >>
     qpat_x_assum `!addr n. MEM (addr,n) (source_memory_write_ranges _ _) /\ _ ==> _`
       (qspecl_then [`w2n a`, `len`] mp_tac) >>
     simp[op_prov_def]) >>
  `off < dimword (:256)` by
    (`ssa_form fn` by fs[wf_ssa_def] >>
     `MEM (Ptr (Allocation aid) (SOME off))
       (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by simp[] >>
     drule_all loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word >> simp[]) >>
  `w2n a = b + off` by metis_tac[dse_mstore_address_nat] >>
  qexistsl_tac [`i`, `b`, `off`, `len`] >> fs[ADD_COMM]
QED

Theorem dse_dynamic_mstore_kill_same_latest[local]:
  new_h = old_h ++ suffix /\
  bp_latest_dynamic_root_event old_h aid = SOME i /\
  bp_latest_dynamic_root_event new_h aid = SOME i /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  dse_region_matches_history old_h (K (SOME i)) loc old_s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history new_h (K (SOME i)) loc new_s (w2n (new_addr:bytes32)) 32 ==>
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32
Proof
  strip_tac >>
  `SUC i < LENGTH old_h` by metis_tac[bp_latest_dynamic_root_event_spec] >>
  `i < LENGTH old_h` by decide_tac >>
  gvs[dse_region_matches_history_def] >>
  `bp_dynamic_root_event old_h i aid b /\ b < dimword (:256)` by
    fs[dse_root_region_def, bp_root_base_def] >>
  `bp_dynamic_root_event (old_h ++ suffix) i aid b' /\ b' < dimword (:256)` by
    fs[dse_root_region_def, bp_root_base_def] >>
  `bp_dynamic_root_event old_h i aid b'` by
    (qpat_x_assum `bp_dynamic_root_event (old_h ++ suffix) i aid b'` mp_tac >>
     `i < LENGTH old_h` by decide_tac >>
     asm_simp_tac bool_ss [bp_dynamic_root_event_append]) >>
  `b = b'` by metis_tac[bp_dynamic_root_event_canonical_base] >>
  gvs[]
QED

Theorem dse_dynamic_mstore_kill_no_new_event:
  new_h = old_h ++ suffix /\
  (!j b. LENGTH old_h <= SUC j /\ SUC j < LENGTH new_h ==>
    ~bp_dynamic_root_event new_h j aid b) /\
  bp_latest_dynamic_root_event old_h aid = SOME i /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  dse_region_matches_history old_h (K (SOME i)) loc old_s (w2n (old_addr:bytes32)) 32 /\
  dse_region_matches_history new_h (K (SOME i)) loc new_s (w2n (new_addr:bytes32)) 32 ==>
  bp_latest_dynamic_root_event new_h aid = SOME i /\
  w2n new_addr <= w2n old_addr /\ w2n old_addr + 32 <= w2n new_addr + 32
Proof
  metis_tac[bp_latest_dynamic_root_event_append, dse_dynamic_mstore_kill_same_latest]
QED

Theorem dse_dynamic_clobber_covers_pending_span:
  frame_history vs C stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_alloca = SOME (Allocation aid) /\
  loc.ml_offset = SOME k /\ loc.ml_size = SOME m /\ 0 < m /\
  dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst /\
  step_inst_base inst s = OK post /\ access_ok lo G fn inst s /\
  ~in_revert_forward fn s /\
  h = old_h ++ suffix /\
  (!j b. LENGTH old_h <= SUC j /\ SUC j < LENGTH h ==>
    ~bp_dynamic_root_event h j aid b) /\
  bp_latest_dynamic_root_event old_h aid = SOME i /\
  dse_region_matches_history old_h (K (SOME i)) loc old_s addr m ==>
  ?a n. MEM (a,n) (source_memory_write_ranges inst s) /\
        a <= addr /\ addr + m <= a + n
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all dse_dynamic_clobber_at_tracked_cut >> strip_tac >>
  `bp_latest_dynamic_root_event h aid = SOME i` by
    metis_tac[bp_latest_dynamic_root_event_append] >>
  `i < LENGTH old_h` by
    (qpat_assum `bp_latest_dynamic_root_event old_h _ = SOME _`
       (mp_tac o MATCH_MP bp_latest_dynamic_root_event_spec) >>
     simp[] >> decide_tac) >>
  qpat_x_assum `dse_region_matches_history _ _ _ _ _ _` mp_tac >>
  simp[dse_region_matches_history_def] >> strip_tac >>
  `bp_dynamic_root_event old_h i aid b' /\ b' < dimword (:256)` by
    fs[dse_root_region_def, bp_root_base_def] >>
  `bp_dynamic_root_event h i aid b'` by metis_tac[bp_dynamic_root_event_append] >>
  `b = b'` by metis_tac[bp_dynamic_root_event_canonical_base, optionTheory.SOME_11] >>
  qexistsl_tac [`b + off`, `len`] >> fs[] >> decide_tac
QED

Theorem dse_dynamic_clobber_discharges_pending_span:
  frame_history vs C stk PG G tn fn inst s hs h /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  dse_dynamic_root fn loc = SOME aid /\
  loc.ml_alloca = SOME (Allocation aid) /\
  loc.ml_offset = SOME k /\ loc.ml_size = SOME m /\ 0 < m /\
  dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc inst /\
  step_inst_base inst s = OK post /\ access_ok lo G fn inst s /\
  ~in_revert_forward fn s /\
  h = old_h ++ suffix /\
  (!j b. LENGTH old_h <= SUC j /\ SUC j < LENGTH h ==>
    ~bp_dynamic_root_event h j aid b) /\
  bp_latest_dynamic_root_event old_h aid = SOME i /\
  dse_region_matches_history old_h (K (SOME i)) loc old_s addr m /\
  source_memory_write_ranges inst s = [(a,LENGTH bytes)] /\
  dse_pending_memory Pm s t ==>
  dse_pending_memory
    (FILTER (\(b,n). ~(a <= b /\ b+n <= a+LENGTH bytes)) Pm)
    (write_memory_with_expansion a bytes s)
    (write_memory_with_expansion a bytes t) /\
  ~MEM (addr,m) (FILTER (\(b,n). ~(a <= b /\ b+n <= a+LENGTH bytes)) Pm)
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all dse_dynamic_clobber_covers_pending_span >>
  simp[MEM_FILTER, deadStoreElimMemoryTheory.dse_pending_memory_overwrite]
QED

Theorem dse_latest_mstore_region_from_provenance:
  frame_reachable_while (\G tn fn inst s. ~decode_stop G tn fn s)
    vs C stk PG G tn fn inst s /\
  ~decode_stop G tn fn s /\ ~in_revert_forward fn s /\
  ptr_discipline_of o2_ptr_ok lo C vs /\ ssa_form fn /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ IS_SOME (eval_operand value s) /\
  bp = bp_analyze (cfg_analyze fn) fn /\
  bp_get_write_location dfg bp inst AddrSp_Memory = loc /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME 32 /\ dse_root_region h s (SOME i) aid b sz /\
  FLOOKUP G v = SOME (b,sz) /\ a = n2w (b + k) ==>
  dse_region_matches_history h (K (SOME i)) loc s (w2n a) 32
Proof
  strip_tac >>
  `access_ok lo G fn inst s` by
    (qpat_x_assum `ptr_discipline_of _ _ _ _` mp_tac >>
     simp[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >>
     metis_tac[]) >>
  `b <= w2n a /\ w2n a + 32 <= b + sz` by
    (Cases_on `eval_operand value s` >> fs[] >>
     drule_all dse_mstore_access_bound_from_provenance >> simp[]) >>
  `b < dimword (:256)` by fs[dse_root_region_def] >>
  `bp_get_ptrs bp v = [Ptr (Allocation aid) (SOME k)]` by
    metis_tac[dse_mstore_allocated_write_tracks_address] >>
  `k < dimword (:256)` by metis_tac[loadElimBPWriteHistoryTheory.le_bp_fixed_offset_in_word, MEM] >>
  `w2n a = b + k` by metis_tac[dse_mstore_address_nat] >>
  simp[dse_region_matches_history_def] >> qexists_tac `sz` >> simp[] >> decide_tac
QED

Theorem dse_read_reachable_prepend[local]:
  MEM succ (cfg_succs_of cfg bb.bb_label) /\
  RTC (\a b. MEM b (cfg_succs_of cfg a)) succ target.bb_label /\
  MEM target fn.fn_blocks /\
  dse_read_reachable cfg aliases bp loc space fn id target j ==>
  dse_read_reachable cfg aliases bp loc space fn id bb k
Proof
  simp[dse_read_reachable_def] >> rpt strip_tac
  >- (rename1 `(EL read_idx target.bb_instructions).inst_id <> id` >>
      disj2_tac >> qexistsl_tac [`succ`, `target`, `read_idx`] >> simp[]) >>
  rename1 `(EL read_idx read_bb.bb_instructions).inst_id <> id` >>
  disj2_tac >> qexistsl_tac [`succ`, `read_bb`, `read_idx`] >> simp[] >>
  irule RTC_TRANS >> qexists_tac `succ_lbl` >> simp[] >>
  simp[Once RTC_CASES2] >> metis_tac[]
QED

Theorem dse_read_reachable_from_later_cut[local]:
  wf_function fn /\ cfg = cfg_analyze fn /\ is_fn_path fn (bb.bb_label::path) /\
  LAST (bb.bb_label::path) = target.bb_label /\
  MEM bb fn.fn_blocks /\ MEM target fn.fn_blocks /\ (path = [] ==> k <= j) /\
  dse_read_reachable cfg aliases bp loc space fn id target j ==>
  dse_read_reachable cfg aliases bp loc space fn id bb k
Proof
  strip_tac >> Cases_on `path` >> gvs[]
  >- (`bb = target` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
      gvs[dse_read_reachable_def] >>
      rpt strip_tac >> gvs[]
      >- (disj1_tac >> goal_assum (drule_at Any) >> simp[] >> decide_tac) >>
      rename1 `MEM next (cfg_succs_of _ bb.bb_label)` >>
      rename1 `(EL read_idx read_bb.bb_instructions).inst_id <> id` >>
      disj2_tac >> qexistsl_tac [`next`, `read_bb`, `read_idx`] >> simp[]) >>
  rename1 `is_fn_path fn (bb.bb_label::succ::rest)` >>
  fs[is_fn_path_def] >>
  irule dse_read_reachable_prepend >>
  qexistsl_tac [`j`, `succ`, `target`] >> simp[] >>
  conj_tac >- metis_tac[venomWfPropsTheory.fn_cfg_edge_succs] >>
  irule RTC_MONOTONE >> qexists_tac `fn_cfg_edge fn` >>
  simp[venomWfPropsTheory.fn_cfg_edge_succs] >>
  mp_tac (Q.SPECL [`fn`, `succ::rest`] venomExecProofsTheory.is_fn_path_rtc) >> simp[]
QED

Theorem dse_read_reachable_from_history_cut:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
  MEM (prior,pre) h /\ MEM bb fn.fn_blocks /\ bb.bb_label = pre.vs_current_bb /\
  MEM target fn.fn_blocks /\ target.bb_label = s.vs_current_bb /\
  dse_read_reachable (cfg_analyze fn) aliases bp loc space fn id target s.vs_inst_idx ==>
  dse_read_reachable (cfg_analyze fn) aliases bp loc space fn id bb pre.vs_inst_idx
Proof
  strip_tac >> drule_all frame_history_cfg_suffix >> strip_tac >>
  irule dse_read_reachable_from_later_cut >> simp[] >>
  qexistsl_tac [`s.vs_inst_idx`, `path`, `target`] >> simp[]
QED

Theorem dse_clobber_free_cfg_route[local]:
  !p. p <> [] /\ wf_function fn /\ is_fn_path fn p /\
    EVERY (block_no_full_clobber bp space loc fn) (FRONT p) ==>
    RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a) /\
               block_no_full_clobber bp space loc fn a) (HD p) (LAST p)
Proof
  Induct >> simp[] >> Cases_on `p` >> simp[is_fn_path_def, FRONT_CONS] >>
  rpt strip_tac >> simp[Once RTC_CASES1] >>
  rename1 `fn_cfg_edge fn a b` >>
  disj2_tac >> qexists_tac `b` >> conj_tac
  >- metis_tac[venomWfPropsTheory.fn_cfg_edge_succs] >>
  qpat_x_assum `_ ==> RTC _ _ _` mp_tac >> simp[]
QED

Theorem dse_dead_readable_rerun_path_clobber:
  wf_function fn /\ is_fn_path fn (bb.bb_label::path) /\
  LAST (bb.bb_label::path) = rbb.bb_label /\
  MEM bb fn.fn_blocks /\ MEM rbb fn.fn_blocks /\
  (path = [] ==> idx < k) /\ k < LENGTH rbb.bb_instructions /\
  (EL k rbb.bb_instructions).inst_id = aid /\
  dse_dynamic_root fn loc = SOME aid /\
  dse_read_reachable (cfg_analyze fn) aliases bp loc space fn (EL idx bb.bb_instructions).inst_id rbb k /\
  ~dse_mem_def_live_with_rerun (cfg_analyze fn) aliases bp loc space fn bb idx ==>
  case path of
    [] =>
      (?j. idx < j /\ j < k /\
           dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j bb.bb_instructions))
  | succ::rest =>
      (?j. idx < j /\ j < LENGTH bb.bb_instructions /\
           dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j bb.bb_instructions)) \/
      (?lbl. MEM lbl (FRONT (succ::rest)) /\ ~block_no_full_clobber bp space loc fn lbl) \/
      (?j. j < k /\
           dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j rbb.bb_instructions))
Proof
  strip_tac >>
  `~dse_reaches_clobber_free (cfg_analyze fn) bp loc space fn bb idx rbb k` by
    metis_tac[dse_mem_def_live_with_rerun_def] >>
  Cases_on `path` >> gvs[]
  >- (`bb = rbb` by metis_tac[venomExecProofsTheory.same_label_same_block] >>
      gvs[dse_reaches_clobber_free_def] >> qexists_tac `j` >> simp[]) >>
  rename1 `is_fn_path fn (bb.bb_label::succ::rest)` >>
  CCONTR_TAC >> gvs[is_fn_path_def, GSYM EVERY_MEM] >>
  `LAST (succ::rest) = rbb.bb_label` by (Cases_on `rest` >> gvs[]) >>
  `RTC (\a b. MEM b (cfg_succs_of (cfg_analyze fn) a) /\
              block_no_full_clobber bp space loc fn a) succ rbb.bb_label` by
    (mp_tac (Q.SPEC `succ::rest` dse_clobber_free_cfg_route) >>
     simp[EVERY_MEM] >> metis_tac[]) >>
  `MEM succ (cfg_succs_of (cfg_analyze fn) bb.bb_label)` by
    metis_tac[venomWfPropsTheory.fn_cfg_edge_succs] >>
  qpat_x_assum `~dse_reaches_clobber_free _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[dse_reaches_clobber_free_def] >>
  disj2_tac >> qexists_tac `succ` >> simp[] >> metis_tac[]
QED

Theorem dse_clobber_free_prepend_same_block[local]:
  ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL (SUC idx) bb.bb_instructions) /\
  (rbb = bb /\ k = SUC idx \/
   dse_reaches_clobber_free cfg bp loc space fn bb (SUC idx) rbb k) ==>
  dse_reaches_clobber_free cfg bp loc space fn bb idx rbb k
Proof
  simp[dse_reaches_clobber_free_def] >> rpt strip_tac
  >- (disj1_tac >> simp[] >> decide_tac)
  >- (disj1_tac >> simp[] >> rpt strip_tac >>
      `j = SUC idx \/ SUC idx < j` by decide_tac >> metis_tac[]) >>
  disj2_tac >> qexists_tac `succ_lbl` >> simp[] >> rpt strip_tac >>
  `j = SUC idx \/ SUC idx < j` by decide_tac >> metis_tac[]
QED

Theorem dse_clobber_free_prepend_block_edge[local]:
  wf_function fn /\ MEM succ fn.fn_blocks /\
  MEM succ.bb_label (cfg_succs_of cfg bb.bb_label) /\
  (!j. idx < j /\ j < LENGTH bb.bb_instructions ==>
    ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j bb.bb_instructions)) /\
  (!j. j <= e ==>
    ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j succ.bb_instructions)) /\
  (rbb = succ /\ k = e \/ dse_reaches_clobber_free cfg bp loc space fn succ e rbb k) ==>
  dse_reaches_clobber_free cfg bp loc space fn bb idx rbb k
Proof
  simp[dse_reaches_clobber_free_def] >> rpt strip_tac >> disj2_tac
  >- (qexists_tac `succ.bb_label` >> simp[] >> rpt strip_tac >>
      `j <= e` by decide_tac >> simp[])
  >- (qexists_tac `succ.bb_label` >> simp[] >> rpt strip_tac >>
      `j <= e \/ e < j` by decide_tac >> metis_tac[]) >>
  qexists_tac `succ.bb_label` >> simp[] >>
  irule (cj 2 RTC_RULES) >> qexists_tac `succ_lbl` >> simp[] >>
  irule block_no_full_clobber_from_instructions >> simp[EVERY_EL] >>
  rpt strip_tac >> `n <= e \/ e < n` by decide_tac >> metis_tac[]
QED

Theorem dse_origin_edge_prepend[local]:
  origin_edge C (OriginSnapshot fn PG G om inst s) edge
    (OriginSnapshot fn' PG' G' om' next u) /\
  wf_function fn /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  MEM succ fn.fn_blocks /\ succ.bb_label = u.vs_current_bb /\
  loc.ml_size <> SOME 0 /\
  ~dse_inst_clobbers (dfg_build_function fn) bp space loc next /\
  (rbb = succ /\ k = u.vs_inst_idx \/
   dse_reaches_clobber_free (cfg_analyze fn) bp loc space fn succ u.vs_inst_idx rbb k) ==>
  dse_reaches_clobber_free (cfg_analyze fn) bp loc space fn bb s.vs_inst_idx rbb k
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `active_inst fn inst s /\ active_inst fn next u` by
    (Cases_on `edge` >> gvs[origin_edge_def]) >>
  pop_assum strip_assume_tac >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions /\ EL s.vs_inst_idx bb.bb_instructions = inst /\
   EL u.vs_inst_idx succ.bb_instructions = next` by
    (fs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  pop_assum strip_assume_tac >>
  Cases_on `edge` >>
  qpat_x_assum `origin_edge _ _ _ _`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [origin_edge_def])
  >- (drule_all step_preserves_control_flow >> strip_tac >>
      `succ = bb` by (irule same_label_same_block >> fs[] >> metis_tac[]) >>
      gvs[] >> metis_tac[dse_clobber_free_prepend_same_block])
  >- (`fn_cfg_edge fn bb.bb_label succ.bb_label` by
        metis_tac[active_terminator_cfg_transition] >>
      `SUC s.vs_inst_idx = LENGTH bb.bb_instructions` by
        (`bb_well_formed bb` by metis_tac[wf_function_bb_well_formed] >>
         fs[bb_well_formed_def] >>
         `s.vs_inst_idx = PRE (LENGTH bb.bb_instructions)` by metis_tac[] >>
         decide_tac) >>
      `u.vs_inst_idx = phi_prefix_length succ.bb_instructions` by
        metis_tac[enters_block_entry_index, same_label_same_block] >>
      irule (Q.INST [`succ` |-> `succ`, `e` |-> `u.vs_inst_idx`]
        dse_clobber_free_prepend_block_edge) >>
      simp[] >> qexistsl_tac [`succ`, `u`] >>
      `MEM succ.bb_label (cfg_succs_of (cfg_analyze fn) s.vs_current_bb)` by
        metis_tac[fn_cfg_edge_succs] >>
      `!j. j <= u.vs_inst_idx ==>
         ~dse_inst_clobbers (dfg_build_function fn) bp space loc (EL j succ.bb_instructions)` by
        (rpt strip_tac >> Cases_on `j = u.vs_inst_idx` >- metis_tac[] >>
         `j < phi_prefix_length succ.bb_instructions` by decide_tac >>
         metis_tac[phi_prefix_length_el_phi, dse_phi_no_clobber]) >>
      asm_rewrite_tac [AND_CLAUSES])
  >> drule return_binding_current_bb >> strip_tac >>
  `succ = bb` by (irule same_label_same_block >> fs[] >> metis_tac[]) >>
  gvs[] >> metis_tac[dse_clobber_free_prepend_same_block]
QED

Theorem dse_origin_clobber_free_route[local]:
  !C src rest. origin_chain C src rest ==>
  !fn PG G om inst s bb PG' G' om' target t rbb.
    src = OriginSnapshot fn PG G om inst s /\
    LAST (OriginObserve src::rest) = OriginObserve (OriginSnapshot fn PG' G' om' target t) /\
    wf_function fn /\ MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
    MEM rbb fn.fn_blocks /\ rbb.bb_label = t.vs_current_bb /\
    loc.ml_size <> SOME 0 /\
    EVERY (\(j,u). ~dse_inst_clobbers (dfg_build_function fn) bp space loc j)
      (origin_observations rest) ==>
    (rest = [] /\ rbb = bb /\ t.vs_inst_idx = s.vs_inst_idx) \/
    dse_reaches_clobber_free (cfg_analyze fn) bp loc space fn bb s.vs_inst_idx rbb t.vs_inst_idx
Proof
  ho_match_mp_tac origin_chain_ind >> conj_tac
  >- (simp[] >> rpt strip_tac >> metis_tac[same_label_same_block]) >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >>
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  rename1 `origin_edge C _ e dst` >> Cases_on `dst` >>
  gvs[LAST_CONS] >>
  rename1 `origin_edge C (OriginSnapshot fn PG G om inst s) e
      (OriginSnapshot fn' PN GN mn next u)` >>
  `fn' = fn /\ active_inst fn next u /\
   origin_observations (e::OriginObserve (OriginSnapshot fn' PN GN mn next u)::rest) =
     (next,u)::origin_observations rest` by
    (Cases_on `e` >> gvs[origin_edge_def, origin_observations_def]) >>
  pop_assum strip_assume_tac >> gvs[] >>
  `?succ. MEM succ fn.fn_blocks /\ succ.bb_label = u.vs_current_bb` by
    metis_tac[active_inst_def] >>
  pop_assum strip_assume_tac >>
  first_x_assum (qspecl_then [`succ`, `rbb`] mp_tac) >>
  simp[] >> strip_tac >> metis_tac[dse_origin_edge_prepend]
QED

Theorem dse_history_clobber_free_route:
  frame_history vs C stk PG G tn fn target t hs h /\ wf_function fn /\
  SUC j < LENGTH h /\ EL j h = (inst,s) /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  MEM rbb fn.fn_blocks /\ rbb.bb_label = t.vs_current_bb /\
  loc.ml_size <> SOME 0 /\
  (!q. j < q /\ q < LENGTH h ==>
     ~dse_inst_clobbers (dfg_build_function fn) bp space loc (FST (EL q h))) ==>
  dse_reaches_clobber_free (cfg_analyze fn) bp loc space fn bb s.vs_inst_idx rbb t.vs_inst_idx
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `j < LENGTH h` by decide_tac >>
  drule_all frame_history_origin_suffix >> strip_tac >>
  `origin_observations rest = DROP (SUC j) h` by
    (qpat_assum `h = origin_observations _` SUBST1_TAC >>
     simp[origin_observations_def, rich_listTheory.DROP_APPEND2, ADD1]) >>
  qpat_x_assum `h = origin_observations _` kall_tac >>
  `rest <> []` by
    (strip_tac >> qpat_x_assum `origin_observations rest = _` (mp_tac o Q.AP_TERM `LENGTH`) >>
     simp[origin_observations_def, LENGTH_DROP] >> decide_tac) >>
  `EVERY (\(k,u). ~dse_inst_clobbers (dfg_build_function fn) bp space loc k)
    (origin_observations rest)` by
    (simp[EVERY_EL, LENGTH_DROP, EL_DROP, pairTheory.UNCURRY] >>
     rpt strip_tac >> first_x_assum irule >> decide_tac) >>
  qpat_x_assum `origin_observations rest = DROP _ _` kall_tac >>
  drule dse_origin_clobber_free_route >> simp[] >>
  disch_then (qspecl_then [`bb`, `rbb`] mp_tac) >> simp[]
QED

Theorem dse_dead_readable_rerun_first_history_clobber[local]:
  frame_history vs C stk PG G tn fn rerun t hs h /\ wf_function fn /\
  SUC j < LENGTH h /\ EL j h = (inst,s) /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  MEM rbb fn.fn_blocks /\ rbb.bb_label = t.vs_current_bb /\
  rerun.inst_opcode = DALLOCA /\ rerun.inst_id = aid /\
  loc.ml_size = SOME m /\ 0 < m /\
  dse_dynamic_root fn loc = SOME aid /\
  dse_read_reachable (cfg_analyze fn) aliases bp loc AddrSp_Memory fn
    (EL s.vs_inst_idx bb.bb_instructions).inst_id rbb t.vs_inst_idx /\
  ~dse_mem_def_live_with_rerun (cfg_analyze fn) aliases bp loc AddrSp_Memory fn bb s.vs_inst_idx ==>
  ?q. j < q /\ SUC q < LENGTH h /\
    dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL q h)) /\
    (!z. j < z /\ z < q ==>
      ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL z h)))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule frame_history_current_endpoint >> strip_tac >>
  drule frameHistoryDefinitionsTheory.frame_history_active >> strip_tac >>
  `t.vs_inst_idx < LENGTH rbb.bb_instructions /\ EL t.vs_inst_idx rbb.bb_instructions = rerun` by
    (fs[active_inst_def] >> metis_tac[same_label_same_block]) >>
  pop_assum strip_assume_tac >>
  `~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc rerun` by
    (simp[dse_inst_clobbers_def, bp_get_write_location_def, write_effects_def,
       is_raw_fmp_opcode_def, all_effects_def, empty_effects_def, ml_empty_def, completely_contains_def] >>
     Cases_on `loc.ml_offset` >> fs[] >> decide_tac) >>
  `?q. j < q /\ q < LENGTH h /\
      dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL q h))` by
    (CCONTR_TAC >> fs[] >>
     `loc.ml_size <> SOME 0` by simp[] >>
     `!q. j < q /\ q < LENGTH h ==>
        ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL q h))` by
       metis_tac[] >>
     drule_all dse_history_clobber_free_route >> strip_tac >>
     metis_tac[dse_mem_def_live_with_rerun_def]) >>
  qspec_then `\q. j < q /\ q < LENGTH h /\
    dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL q h))`
    (mp_tac o BETA_RULE) arithmeticTheory.WOP >>
  impl_tac >- (qexists_tac `q` >> simp[]) >>
  disch_then (qx_choose_then `first` strip_assume_tac) >>
  `SUC first < LENGTH h` by
    (CCONTR_TAC >> `first = PRE (LENGTH h)` by decide_tac >>
     metis_tac[LAST_EL, pairTheory.FST]) >>
  qexists_tac `first` >> simp[] >> rpt strip_tac >>
  `z < LENGTH h` by decide_tac >> metis_tac[]
QED

Theorem frame_history_adjacent_snoc[local]:
  h <> [] /\ R (LAST h) obs /\
  (!j. SUC j < LENGTH h ==> R (EL j h) (EL (SUC j) h)) ==>
  !j. SUC j < LENGTH (h ++ [obs]) ==> R (EL j (h ++ [obs])) (EL (SUC j) (h ++ [obs]))
Proof
  rpt strip_tac >>
  `j < LENGTH h` by (fs[] >> decide_tac) >>
  Cases_on `SUC j < LENGTH h` >> simp[EL_APPEND1, EL_APPEND2] >>
  `SUC j = LENGTH h /\ j = PRE (LENGTH h)` by (fs[] >> decide_tac) >>
  `EL j h = LAST h` by metis_tac[LAST_EL] >>
  simp[]
QED

val dse_adjacent_snoc =
  BETA_RULE (Q.INST [`R` |-> `\p q.
    (FST p).inst_opcode = INVOKE \/
    ?fuel post. step_inst fuel C (FST p) (SND p) = OK post /\
      (~is_terminator (FST p).inst_opcode ==>
        SND q = post with vs_inst_idx := SUC (SND p).vs_inst_idx)`]
    (INST_TYPE [alpha |-> ``:instruction # venom_state``] frame_history_adjacent_snoc));

fun dse_adjacent_snoc_tac h obs =
  mp_tac (Q.INST [`h` |-> h, `obs` |-> obs] dse_adjacent_snoc) >>
  simp[] >> impl_tac;

Theorem dse_frame_history_adjacent[local]:
  !vs C stk PG G tn fn inst s hs h.
  frame_history vs C stk PG G tn fn inst s hs h ==>
  (!j. SUC j < LENGTH h ==>
    (FST (EL j h)).inst_opcode = INVOKE \/
    ?fuel post. step_inst fuel C (FST (EL j h)) (SND (EL j h)) = OK post /\
      (~is_terminator (FST (EL j h)).inst_opcode ==>
        SND (EL (SUC j) h) = post with vs_inst_idx := SUC (SND (EL j h)).vs_inst_idx)) /\
  LIST_REL (\f h0. f.cf_inst.inst_opcode = INVOKE /\
    !j. SUC j < LENGTH h0 ==>
      (FST (EL j h0)).inst_opcode = INVOKE \/
      ?fuel post. step_inst fuel C (FST (EL j h0)) (SND (EL j h0)) = OK post /\
        (~is_terminator (FST (EL j h0)).inst_opcode ==>
          SND (EL (SUC j) h0) = post with vs_inst_idx := SUC (SND (EL j h0)).vs_inst_idx)) stk hs
Proof
  ho_match_mp_tac frame_history_strongind >> rpt conj_tac >>
  rpt gen_tac >> strip_tac >> gvs[]
  >- suspend "ordinary"
  >- suspend "block"
  >> suspend "return"
QED

Resume dse_frame_history_adjacent[ordinary]:
  drule frame_history_current_endpoint >> strip_tac >>
  dse_adjacent_snoc_tac `h` `(inst',s' with vs_inst_idx := SUC s.vs_inst_idx)`
  >- (qexistsl_tac [`fuel`,`s'`] >> simp[]) >> simp[]
QED

Resume dse_frame_history_adjacent[block]:
  drule frame_history_current_endpoint >> strip_tac >>
  dse_adjacent_snoc_tac `h` `(inst',s'')`
  >- (disj2_tac >> qexistsl_tac [`fuel`,`s'`] >> simp[]) >> simp[]
QED

Resume dse_frame_history_adjacent[return]:
  drule frame_history_suspended_endpoints >> simp[] >> strip_tac >>
  dse_adjacent_snoc_tac `caller_h`
    `(inst',s' with vs_inst_idx := SUC f.cf_state.vs_inst_idx)` >> simp[]
QED

Finalise dse_frame_history_adjacent

Theorem dse_history_instruction_at[local]:
  frame_history vs C stk PG G tn fn inst s hs h /\ wf_function fn /\
  k < LENGTH h /\ MEM bb fn.fn_blocks /\
  (SND (EL k h)).vs_current_bb = bb.bb_label ==>
  get_instruction bb (SND (EL k h)).vs_inst_idx = SOME (FST (EL k h))
Proof
  strip_tac >> Cases_on `EL k h` >> fs[] >>
  drule_all frame_history_prefix >> strip_tac >>
  drule frameHistoryDefinitionsTheory.frame_history_active >>
  simp[active_inst_def, get_instruction_def] >> strip_tac >>
  `bb' = bb` by metis_tac[same_label_same_block] >>
  gvs[]
QED

Theorem dse_history_before_dalloca_not_revert_forward[local]:
  frame_history vs C stk PG G tn fn rerun t hs h /\ wf_function fn /\
  q < LENGTH h /\ rerun.inst_opcode = DALLOCA ==>
  ~in_revert_forward fn (SND (EL q h))
Proof
  strip_tac >> CCONTR_TAC >> fs[in_revert_forward_def] >>
  `MEM bb fn.fn_blocks /\
   bb.bb_label = (SND (EL q h)).vs_current_bb` by
    metis_tac[simplifyCfgDefsTheory.lookup_block_member_label] >>
  `?i e. revert_forward_pair bb i e /\
    i <= (SND (EL q h)).vs_inst_idx /\ (SND (EL q h)).vs_inst_idx <= e` by
    (qpat_x_assum `revert_forward_at _ _`
       (strip_assume_tac o REWRITE_RULE [revert_forward_at_def])
     >- (qexistsl_tac [`(SND (EL q h)).vs_inst_idx`,`j`] >>
         simp[] >> fs[revert_forward_pair_def] >> decide_tac)
     >> qexistsl_tac [`j`,`(SND (EL q h)).vs_inst_idx`] >>
     simp[] >> fs[revert_forward_pair_def] >> decide_tac) >>
  pop_assum strip_assume_tac >>
  `i < e` by fs[revert_forward_pair_def] >>
  `!n. q+n < LENGTH h ==>
     (SND (EL (q+n) h)).vs_current_bb = bb.bb_label /\
     i <= (SND (EL (q+n) h)).vs_inst_idx /\ (SND (EL (q+n) h)).vs_inst_idx <= e` by
    (Induct >> simp[] >> strip_tac >>
     `q+n < LENGTH h` by decide_tac >> res_tac >>
     drule_all dse_history_instruction_at >> strip_tac >>
     drule_all lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >>
     disch_then assume_tac >>
     `SUC (q+n) < LENGTH h /\ q+SUC n = SUC (q+n)` by (fs[] >> decide_tac) >>
     `(FST (EL (q+n) h)).inst_opcode <> INVOKE` by
       (qpat_x_assum `(_ /\ _) \/ _` strip_assume_tac >> simp[]) >>
     drule dse_frame_history_adjacent >> strip_tac >>
     qpat_x_assum `!j. SUC j < LENGTH h ==> _` (qspec_then `q+n` mp_tac) >>
     asm_simp_tac bool_ss [] >> strip_tac >>
     `(FST (EL (q+n) h)).inst_opcode <> REVERT` by
       metis_tac[stepWriteFootprintForwardTheory.step_revert_no_normal] >>
     `~is_terminator (FST (EL (q+n) h)).inst_opcode /\
       (SND (EL (q+n) h)).vs_inst_idx < e` by
       (qpat_x_assum `(_ /\ _) \/ _` strip_assume_tac >>
        fs[is_terminator_def] >> decide_tac) >>
     drule_all venomInstProofsTheory.step_preserves_control_flow >>
     strip_tac >> gvs[] >> decide_tac) >>
  `q + (PRE (LENGTH h) - q) = PRE (LENGTH h) /\
    PRE (LENGTH h) < LENGTH h` by decide_tac >>
  `(SND (EL (PRE (LENGTH h)) h)).vs_current_bb = bb.bb_label /\
   i <= (SND (EL (PRE (LENGTH h)) h)).vs_inst_idx /\
   (SND (EL (PRE (LENGTH h)) h)).vs_inst_idx <= e` by
    metis_tac[] >>
  pop_assum (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all dse_history_instruction_at >> strip_tac >>
  drule frame_history_current_endpoint >> strip_tac >>
  `EL (PRE (LENGTH h)) h = (rerun,t)` by metis_tac[LAST_EL] >>
  drule_all lowerDloadPtrForwardTheory.revert_forward_pair_interval_opcode >>
  fs[]
QED

Theorem dse_history_clobber_cut[local]:
  frame_history vs C stk PG G tn fn rerun t hs h /\ wf_function fn /\
  ptr_discipline_of o2_ptr_ok lo C vs /\ rerun.inst_opcode = DALLOCA /\
  SUC q < LENGTH h /\ EL q h = (kill,u) /\ mem_write_ops kill = SOME ops ==>
  ?ps pp pg pt ph post.
    frame_history vs C ps pp pg pt fn kill u ph (TAKE (SUC q) h) /\
    step_inst_base kill u = OK post /\ access_ok lo pg fn kill u /\
    ~in_revert_forward fn u
Proof
  strip_tac >>
  `q < LENGTH h` by decide_tac >>
  drule_all frame_history_prefix >> strip_tac >>
  `kill.inst_opcode <> INVOKE /\
   ~MEM kill.inst_opcode [MLOAD;ILOAD;SHA3] /\
   ~decodeAbortDefs$pure_decode_opcode kill.inst_opcode /\
   kill.inst_opcode <> ASSERT /\ kill.inst_opcode <> NOP` by
    (Cases_on `kill.inst_opcode` >>
     fs[mem_write_ops_def, decodeAbortDefsTheory.pure_decode_opcode_def,
        decodeAbortDefsTheory.operand_only_opcode_def]) >>
  pop_assum (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  `?fuel post. step_inst fuel C kill u = OK post` by
    (qpat_assum `frame_history vs C stk PG G tn fn rerun t hs h`
       (strip_assume_tac o MATCH_MP dse_frame_history_adjacent) >>
     qpat_x_assum `!j. SUC j < LENGTH h ==> _` (qspec_then `q` mp_tac) >>
     simp[] >> metis_tac[]) >>
  pop_assum strip_assume_tac >>
  `~in_revert_forward fn u` by
    metis_tac[dse_history_before_dalloca_not_revert_forward, pairTheory.SND] >>
  `frame_reachable vs C ps pp pg pt fn kill u` by
    metis_tac[frame_history_erasure] >>
  drule_all decodeStopReachTheory.frame_reachable_while_not_decode_stop >>
  strip_tac >>
  `access_ok lo pg fn kill u` by
    (fs[ptr_discipline_of_run_ok, ptr_run_ok_def, ptr_state_ok_def] >> metis_tac[]) >>
  qexistsl_tac [`ps`,`pp`,`pg`,`pt`,`ph`,`post`] >>
  simp[] >> metis_tac[step_inst_non_invoke]
QED

Theorem dse_history_cut_since_store_no_event[local]:
  SUC j <= q /\ q < LENGTH h /\ EL j h = (inst,s) /\ inst.inst_opcode = MSTORE /\
  (!z. j < z /\ SUC z < LENGTH h ==> (FST (EL z h)).inst_id <> aid) ==>
  ?suffix. TAKE (SUC q) h = TAKE (SUC j) h ++ suffix /\
    !z b. LENGTH (TAKE (SUC j) h) <= SUC z /\ SUC z < LENGTH (TAKE (SUC q) h) ==>
      ~bp_dynamic_root_event (TAKE (SUC q) h) z aid b
Proof
  strip_tac >>
  qexists_tac `DROP (SUC j) (TAKE (SUC q) h)` >>
  `SUC j <= SUC q /\ SUC q <= LENGTH h /\ SUC j <= LENGTH h` by decide_tac >>
  conj_tac
  >- metis_tac[TAKE_DROP, TAKE_TAKE] >>
  simp[LENGTH_TAKE] >> rpt strip_tac >>
  `z < SUC q /\ SUC z < LENGTH h /\ j <= z` by decide_tac >>
  fs[bp_dynamic_root_event_def, EL_TAKE] >>
  Cases_on `z = j` >> gvs[] >>
  `j < z /\ SUC z < LENGTH h` by decide_tac >> metis_tac[pairTheory.FST]
QED

Theorem dse_dead_readable_rerun_discharges_pending_span:
  frame_history vs C stk PG G tn fn rerun t hs h /\ wf_function fn /\
  o1_ctx_shape_at ShapeO2 C /\ mem_inv raw_mem_ok C vs /\
  EVERY (o2_ptr_ok P) C.ctx_functions /\ wf_ssa fn /\
  ptr_discipline_of o2_ptr_ok lo C vs /\ bp = bp_analyze (cfg_analyze fn) fn /\
  SUC j < LENGTH h /\ EL j h = (inst,s) /\ inst.inst_opcode = MSTORE /\
  MEM bb fn.fn_blocks /\ bb.bb_label = s.vs_current_bb /\
  MEM rbb fn.fn_blocks /\ rbb.bb_label = t.vs_current_bb /\
  rerun.inst_opcode = DALLOCA /\ rerun.inst_id = aid /\
  (!z. j < z /\ SUC z < LENGTH h ==> (FST (EL z h)).inst_id <> aid) /\
  loc.ml_alloca = SOME (Allocation aid) /\ loc.ml_offset = SOME k /\
  loc.ml_size = SOME m /\ 0 < m /\ dse_dynamic_root fn loc = SOME aid /\
  bp_latest_dynamic_root_event (TAKE (SUC j) h) aid = SOME i /\
  dse_region_matches_history (TAKE (SUC j) h) (K (SOME i)) loc s addr m /\
  dse_read_reachable (cfg_analyze fn) aliases bp loc AddrSp_Memory fn
    (EL s.vs_inst_idx bb.bb_instructions).inst_id rbb t.vs_inst_idx /\
  ~dse_mem_def_live_with_rerun (cfg_analyze fn) aliases bp loc AddrSp_Memory fn bb s.vs_inst_idx ==>
  ?q kill u a n. j < q /\ SUC q < LENGTH h /\ EL q h = (kill,u) /\
    dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc kill /\
    (!z. j < z /\ z < q ==>
      ~dse_inst_clobbers (dfg_build_function fn) bp AddrSp_Memory loc (FST (EL z h))) /\
    MEM (a,n) (source_memory_write_ranges kill u) /\ a <= addr /\ addr + m <= a + n /\
    (!bytes t' Pm.
      source_memory_write_ranges kill u = [(a,LENGTH bytes)] /\
      dse_pending_memory Pm u t' ==>
      dse_pending_memory
        (FILTER (\(b,len). ~(a <= b /\ b+len <= a+LENGTH bytes)) Pm)
        (write_memory_with_expansion a bytes u)
        (write_memory_with_expansion a bytes t') /\
      ~MEM (addr,m) (FILTER (\(b,len). ~(a <= b /\ b+len <= a+LENGTH bytes)) Pm))
Proof
  disch_then (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all dse_dead_readable_rerun_first_history_clobber >> strip_tac >>
  Cases_on `EL q h` >> gvs[] >>
  rename1 `EL q h = (kill,u)` >>
  drule_all dse_allocated_clobber_write_descriptor >> strip_tac >>
  drule_all dse_history_clobber_cut >> strip_tac >>
  `SUC j <= q /\ q < LENGTH h` by decide_tac >>
  pop_assum (REPEAT_TCL CONJUNCTS_THEN assume_tac) >>
  drule_all dse_history_cut_since_store_no_event >> strip_tac >>
  mp_tac (Q.INST [`h` |-> `TAKE (SUC q) h`, `old_h` |-> `TAKE (SUC j) h`,
    `inst` |-> `kill`, `s` |-> `u`, `old_s` |-> `s`,
    `stk` |-> `ps`, `PG` |-> `pp`, `G` |-> `pg`, `tn` |-> `pt`, `hs` |-> `ph`,
    `bp` |-> `bp_analyze (cfg_analyze fn) fn`, `aid` |-> `rerun.inst_id`]
    dse_dynamic_clobber_covers_pending_span) >>
  impl_tac >- asm_simp_tac bool_ss [] >> strip_tac >>
  qexistsl_tac [`q`,`kill`,`u`,`a`,`n`] >>
  simp[MEM_FILTER, deadStoreElimMemoryTheory.dse_pending_memory_overwrite] >>
  rpt strip_tac >> fs[] >>
  irule (SRULE [] deadStoreElimMemoryTheory.dse_pending_memory_overwrite) >> simp[]
QED
