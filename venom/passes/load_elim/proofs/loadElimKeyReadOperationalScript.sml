Theory loadElimKeyReadOperational
Ancestors
  loadElimKeyRead memAliasProps memAliasProofs mem2varBlockSimHelpers deadStoreElimProofs
  venomMemDefs venomEffects words venomInstProps
  basePtrDefs memLocDefs venomState memoryCopyElisionSound loadElimDefs venomInst
  venomExecSemantics venomExecProofs loadElimBPWriteHistory cfgDefs venomWf arithmetic
  finite_map pred_set

Theorem le_memory_read_nonalias_store:
  wf_alias_sets aliases /\ ~ma_may_alias aliases readloc writeloc /\
  allocas_non_overlapping s /\ memloc_within_alloca readloc s /\
  memloc_within_alloca writeloc s /\
  memloc_runtime_region readloc s = SOME (a,addr_space_word_scale AddrSp_Memory) /\
  memloc_runtime_region writeloc s = SOME (b,addr_space_word_scale AddrSp_Memory) /\
  a < dimword (:256) /\ b < dimword (:256) ==>
  le_read_address AddrSp_Memory a (mstore b value s) =
  le_read_address AddrSp_Memory a s
Proof
  strip_tac >> drule_all ma_may_alias_sound >>
  simp[regions_disjoint_def, addr_space_word_scale_def] >>
  strip_tac >> simp[] >> irule mload_mstore_disjoint >> simp[]
QED

Theorem le_storage_read_nonalias_store:
  wf_alias_sets aliases /\ ~ma_may_alias aliases readloc writeloc /\
  allocas_non_overlapping s /\ memloc_within_alloca readloc s /\
  memloc_within_alloca writeloc s /\
  memloc_runtime_region readloc s = SOME (a,addr_space_word_scale AddrSp_Storage) /\
  memloc_runtime_region writeloc s = SOME (b,addr_space_word_scale AddrSp_Storage) /\
  a < dimword (:256) /\ b < dimword (:256) ==>
  le_read_address AddrSp_Storage a (sstore (n2w b) value s) =
  le_read_address AddrSp_Storage a s
Proof
  strip_tac >> drule_all ma_may_alias_sound >>
  simp[regions_disjoint_def, addr_space_word_scale_def] >>
  strip_tac >> simp[] >> irule sload_sstore_disjoint >>
  simp[n2w_11] >> decide_tac
QED

Theorem le_transient_read_nonalias_store:
  wf_alias_sets aliases /\ ~ma_may_alias aliases readloc writeloc /\
  allocas_non_overlapping s /\ memloc_within_alloca readloc s /\
  memloc_within_alloca writeloc s /\
  memloc_runtime_region readloc s = SOME (a,addr_space_word_scale AddrSp_Transient) /\
  memloc_runtime_region writeloc s = SOME (b,addr_space_word_scale AddrSp_Transient) /\
  a < dimword (:256) /\ b < dimword (:256) ==>
  le_read_address AddrSp_Transient a (tstore (n2w b) value s) =
  le_read_address AddrSp_Transient a s
Proof
  strip_tac >> drule_all ma_may_alias_sound >>
  simp[regions_disjoint_def, addr_space_word_scale_def] >>
  strip_tac >> simp[] >> irule tload_tstore_disjoint >>
  simp[n2w_11] >> decide_tac
QED

Theorem le_calldata_read_step_nonterminator:
  step_inst fuel ctx inst s = OK t /\
  ~is_terminator inst.inst_opcode ==>
  le_read_address AddrSp_Calldata a t = le_read_address AddrSp_Calldata a s
Proof
  strip_tac >> drule_all step_preserves_call_ctx >> simp[]
QED

Theorem le_data_read_step_nonterminator:
  step_inst fuel ctx inst s = OK t /\
  ~is_terminator inst.inst_opcode ==>
  le_read_address AddrSp_Data a t = le_read_address AddrSp_Data a s
Proof
  strip_tac >> drule_all step_preserves_data_section >> simp[]
QED

Theorem le_fixed_segment_runtime_word:
  !dfg.
    bp_ptr_sound bp s /\ allocas_in_word s /\
    bp_segment_from_ops dfg bp ops = ml /\ ml_is_fixed ml /\
    ops.iao_size = SOME (Lit (n2w (addr_space_word_scale space))) /\
    eval_operand ops.iao_ofst s = SOME w /\ memloc_within_alloca ml s ==>
    memloc_runtime_region ml s = SOME (w2n w, addr_space_word_scale space)
Proof
  gen_tac >> strip_tac >>
  `addr_space_word_scale space < dimword (:256)` by
    (Cases_on `space` >> simp[addr_space_word_scale_def, dimword_def]) >>
  `IS_SOME (eval_operand ops.iao_ofst s)` by simp[] >>
  drule_all bp_segment_from_ops_runtime_region >>
  strip_tac >>
  Cases_on `ops.iao_ofst` >>
  gvs[bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def,
      memloc_runtime_region_def, eval_operand_def] >>
  rename1 `bp_ptr_from_op bp (Var v)` >>
  Cases_on `bp_ptr_from_op bp (Var v)` >> gvs[] >>
  Cases_on `bp_may_include_untracked_root dfg bp [] v` >> gvs[] >>
  rename1 `bp_ptr_from_op bp (Var v) = SOME ptr` >>
  Cases_on `ptr` >> gvs[] >>
  rename1 `bp_ptr_from_op bp (Var v) = SOME (Ptr alloc off)` >> Cases_on `off` >> gvs[] >>
  Cases_on `alloc` >>
  gvs[memloc_within_alloca_def] >>
  rename1 `FLOOKUP s.vs_allocas aid` >>
  Cases_on `FLOOKUP s.vs_allocas aid` >> gvs[] >>
  fs[allocas_in_word_def] >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME region` >>
  PairCases_on `region` >>
  first_x_assum drule >> simp[] >> decide_tac
QED

Theorem le_configured_read_location:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
       (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)] /\
    inst.inst_operands = [addr] ==>
    bp_get_read_location dfg bp inst space =
      bp_segment_from_ops dfg bp
        <|iao_ofst := addr;
          iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
          iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>
Proof
  gen_tac >> simp[] >> strip_tac >>
  gvs[bp_get_read_location_def, mem_read_ops_def,
      addr_space_word_scale_def, read_effects_def, is_raw_fmp_opcode_def]
QED

(* Shared location-or-normalized-operand choice for both read and write keys. *)
Theorem le_segment_key_address[local]:
  !dfg.
    bp_segment_from_ops dfg bp
      <|iao_ofst := addr;
        iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
        iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|> = ml /\
    eval_operand addr s = SOME w /\ eval_operand (norm addr) s = SOME w /\
    bp_ptr_sound bp s /\ allocas_in_word s /\ memloc_within_alloca ml s ==>
    le_key_address space
      (if use_loc then if ml_is_fixed ml then LK_Loc ml else LK_Op (norm addr)
       else LK_Op (norm addr)) s = SOME (w2n w)
Proof
  gen_tac >> strip_tac >> reverse (Cases_on `use_loc`) >- simp[] >>
  reverse (Cases_on `ml_is_fixed ml`) >- simp[] >>
  `memloc_runtime_region ml s = SOME (w2n w,addr_space_word_scale space)` by
    (irule le_fixed_segment_runtime_word >> simp[] >>
     qexistsl [`bp`, `dfg`, `<|iao_ofst := addr;
       iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
       iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>`] >>
     simp[]) >>
  simp[le_key_address_def, w2n_lt]
QED

Theorem le_configured_read_key_address:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
       (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)] /\
    inst.inst_operands = [addr] /\
    eval_operand addr s = SOME w /\ eval_operand (norm addr) s = SOME w /\
    bp_ptr_sound bp s /\ allocas_in_word s /\
    memloc_within_alloca (bp_get_read_location dfg bp inst space) s ==>
    le_key_address space (load_get_read_key dfg bp space norm inst) s = SOME (w2n w)
Proof
  gen_tac >> strip_tac >> drule_all le_configured_read_location >> strip_tac >>
  simp[load_get_read_key_def] >>
  irule le_segment_key_address >> gvs[] >> qexistsl [`bp`, `dfg`] >> simp[]
QED

Theorem le_dload_key_address:
  !dfg.
    inst.inst_opcode = DLOAD /\ inst.inst_operands = [addr] /\
    eval_operand (norm addr) s = SOME w ==>
    le_key_address AddrSp_Data (load_get_read_key dfg bp AddrSp_Data norm inst) s =
      SOME (w2n w)
Proof
  simp[load_get_read_key_def, use_memloc_for_read_def]
QED

Theorem le_configured_write_location:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
    inst.inst_operands = [addr;value] ==>
    bp_get_write_location dfg bp inst space =
      bp_segment_from_ops dfg bp
        <|iao_ofst := addr;
          iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
          iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>
Proof
  gen_tac >> simp[] >> strip_tac >>
  gvs[bp_get_write_location_def, mem_write_ops_def,
      addr_space_word_scale_def, write_effects_def, is_raw_fmp_opcode_def]
QED

Theorem le_configured_write_key_address:
  !dfg.
    MEM (inst.inst_opcode,space)
      [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
    inst.inst_operands = [addr;value] /\
    eval_operand addr s = SOME w /\ eval_operand (norm addr) s = SOME w /\
    bp_ptr_sound bp s /\ allocas_in_word s /\
    memloc_within_alloca (bp_get_write_location dfg bp inst space) s ==>
    le_key_address space (load_get_write_key dfg bp space norm inst) s = SOME (w2n w)
Proof
  gen_tac >> strip_tac >> drule_all le_configured_write_location >> strip_tac >>
  simp[load_get_write_key_def] >>
  irule le_segment_key_address >> gvs[] >> qexistsl [`bp`, `dfg`] >> simp[]
QED

Theorem le_terminator_readonly_fields:
  step_inst fuel ctx inst s = OK t /\ is_terminator inst.inst_opcode ==>
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> Cases_on `inst.inst_opcode` >> gvs[is_terminator_def] >>
  qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
  simp[Once step_inst_def] >>
  simp[step_inst_base_opcode_eqs] >>
  simp[jump_to_def] >>
  gvs[AllCaseEqs(), PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  pairarg_tac >> gvs[]
QED

Theorem le_step_readonly_fields:
  step_inst fuel ctx inst s = OK t ==>
  t.vs_call_ctx = s.vs_call_ctx /\ t.vs_data_section = s.vs_data_section
Proof
  strip_tac >> Cases_on `is_terminator inst.inst_opcode`
  >- (drule_all le_terminator_readonly_fields >> simp[]) >>
  conj_tac
  >- (drule_all step_preserves_call_ctx >> simp[]) >>
  drule_all step_preserves_data_section >> simp[]
QED

Theorem le_calldata_read_step:
  step_inst fuel ctx inst s = OK t ==>
  le_read_address AddrSp_Calldata a t = le_read_address AddrSp_Calldata a s
Proof
  strip_tac >> drule le_step_readonly_fields >> simp[]
QED

Theorem le_data_read_step:
  step_inst fuel ctx inst s = OK t ==>
  le_read_address AddrSp_Data a t = le_read_address AddrSp_Data a s
Proof
  strip_tac >> drule le_step_readonly_fields >> simp[]
QED

Theorem le_calldata_read_phis:
  eval_phis s insts = OK t ==>
  le_read_address AddrSp_Calldata a t = le_read_address AddrSp_Calldata a s
Proof
  strip_tac >> drule eval_phis_only_updates_vs_vars >>
  disch_then SUBST1_TAC >> simp[]
QED

Theorem le_data_read_phis:
  eval_phis s insts = OK t ==>
  le_read_address AddrSp_Data a t = le_read_address AddrSp_Data a s
Proof
  strip_tac >> drule eval_phis_only_updates_vs_vars >>
  disch_then SUBST1_TAC >> simp[]
QED

Triviality le_fixed_segment_key_shape:
  ssa_form fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  ops.iao_size = SOME (Lit (n2w (addr_space_word_scale space))) /\
  bp_segment_from_ops dfg bp ops = ml ==>
  le_rooted_key space
    (if use_loc then if ml_is_fixed ml then LK_Loc ml else LK_Op op else LK_Op op)
Proof
  strip_tac >> qpat_x_assum `bp = bp_analyze _ _` SUBST_ALL_TAC >>
  reverse (Cases_on `use_loc`) >- simp[le_rooted_key_def] >>
  reverse (Cases_on `ml_is_fixed ml`) >- simp[le_rooted_key_def] >>
  `addr_space_word_scale space < dimword (:256)` by
    (Cases_on `space` >> simp[addr_space_word_scale_def, dimword_def]) >>
  Cases_on `ops.iao_ofst` >>
  gvs[bp_segment_from_ops_def, ml_is_fixed_def, ml_undefined_def,
      le_rooted_key_def, w2n_lt, LESS_MOD] >>
  rename1 `ops.iao_ofst = Var v` >>
  Cases_on `bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v)` >>
  Cases_on `bp_may_include_untracked_root dfg (bp_analyze (cfg_analyze fn) fn) [] v` >>
  gvs[] >> rename1 `bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) = SOME p` >>
  Cases_on `p` >> gvs[] >>
  rename1 `IS_SOME offset` >> Cases_on `offset` >> gvs[] >>
  rename1 `bp_ptr_from_op (bp_analyze (cfg_analyze fn) fn) (Var v) =
    SOME (Ptr alloc (SOME off))` >>
  `MEM (Ptr alloc (SOME off)) (bp_get_ptrs (bp_analyze (cfg_analyze fn) fn) v)` by
    (qpat_x_assum `bp_ptr_from_op _ _ = _` mp_tac >>
     simp[bp_ptr_from_op_def, AllCaseEqs()]) >>
  metis_tac[le_bp_fixed_offset_in_word]
QED

Theorem le_configured_read_rooted_key:
  ssa_form fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  MEM (inst.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)] /\
  inst.inst_operands = [addr] ==>
  le_rooted_key space (load_get_read_key dfg bp space norm inst)
Proof
  strip_tac >> drule_all le_configured_read_location >> strip_tac >>
  simp[load_get_read_key_def] >>
  irule le_fixed_segment_key_shape >> simp[] >>
  qexistsl_tac [`dfg`, `fn`] >>
  qexists_tac `<|iao_ofst := addr;
    iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
    iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>` >>
  gvs[]
QED

Theorem le_configured_write_rooted_key:
  ssa_form fn /\ bp = bp_analyze (cfg_analyze fn) fn /\
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage);
     (TSTORE,AddrSp_Transient)] /\
  inst.inst_operands = [addr;value] ==>
  le_rooted_key space (load_get_write_key dfg bp space norm inst)
Proof
  strip_tac >> drule_all le_configured_write_location >> strip_tac >>
  simp[load_get_write_key_def] >>
  irule le_fixed_segment_key_shape >> simp[] >>
  qexistsl_tac [`dfg`, `fn`] >>
  qexists_tac `<|iao_ofst := addr;
    iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
    iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|>` >>
  gvs[]
QED

Definition le_location_range_def:
  le_location_range sites ml a n <=>
    (ml.ml_size = NONE \/ ml.ml_size = SOME n) /\
    case ml.ml_alloca of
      NONE => (!off. ml.ml_offset = SOME off ==> a = off)
    | SOME (Allocation aid) =>
        ?b z. sites aid = SOME (b,z) /\
              (!off. ml.ml_offset = SOME off ==> a = b + off) /\
              b <= a /\ a + n <= b + z
End

Theorem le_segment_location_range:
  eval_operand ops.iao_ofst s = SOME w /\
  (!sz. ops.iao_size = SOME (Lit sz) ==> len = w2n sz) /\
  (!v aid delta. ops.iao_ofst = Var v /\
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root dfg bp [] v ==>
    ?b z. sites aid = SOME (b,z) /\ b <= w2n w /\ w2n w + len <= b + z /\
          (!d. delta = SOME d ==> w2n w = b + d)) ==>
  le_location_range sites (bp_segment_from_ops dfg bp ops) (w2n w) len
Proof
  strip_tac >>
  qabbrev_tac `sz = case ops.iao_size of SOME (Lit szword) => SOME (w2n szword) | _ => NONE` >>
  `!m. m = sz ==> m = NONE \/ m = SOME len` by
    (simp[Abbr `sz`] >> namedCases_on `ops.iao_size` ["", "szop"] >>
     simp[] >> Cases_on `szop` >> fs[]) >>
  namedCases_on `ops.iao_ofst` ["lit", "v", "lbl"]
  >- (fs[eval_operand_def] >>
      simp[bp_segment_from_ops_def, le_location_range_def] >>
      qpat_x_assum `!m. m = sz ==> _` mp_tac >> simp[Abbr `sz`])
  >- (Cases_on `bp_ptr_from_op bp (Var v)` >>
      Cases_on `bp_may_include_untracked_root dfg bp [] v` >>
      gvs[bp_segment_from_ops_def, le_location_range_def, Abbr `sz`] >>
      rename1 `bp_ptr_from_op bp (Var v) = SOME ptr` >>
      namedCases_on `ptr` ["alloc delta"] >> namedCases_on `alloc` ["aid"] >>
      gvs[le_location_range_def] >> metis_tac[]) >>
  simp[bp_segment_from_ops_def, le_location_range_def, ml_undefined_def]
QED

Theorem le_word_segment_location:
  bp_segment_from_ops dfg bp
    <|iao_ofst := op;
      iao_size := SOME (Lit (n2w (addr_space_word_scale space)));
      iao_max_size := SOME (Lit (n2w (addr_space_word_scale space)))|> =
  operand_to_memloc dfg bp space op
Proof
  Cases_on `op` >> Cases_on `space` >>
  simp[operand_to_memloc_def, bp_segment_from_ops_def, addr_space_word_scale_def,
       dimword_def]
QED

Theorem le_operand_location_range:
  eval_operand op s = SOME w /\
  (!v aid delta. op = Var v /\
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) delta) /\
    ~bp_may_include_untracked_root dfg bp [] v ==>
    ?b z. sites aid = SOME (b,z) /\ b <= w2n w /\
      w2n w + addr_space_word_scale space <= b + z /\
      (!d. delta = SOME d ==> w2n w = b + d)) ==>
  le_location_range sites (operand_to_memloc dfg bp space op) (w2n w)
    (addr_space_word_scale space)
Proof
  strip_tac >> PURE_REWRITE_TAC[GSYM le_word_segment_location] >>
  irule le_segment_location_range >> simp[] >>
  Cases_on `space` >> simp[addr_space_word_scale_def, dimword_def] >> metis_tac[]
QED

Theorem le_fixed_key_location_range:
  le_key_address_at sites space (LK_Loc ml) s = SOME a /\
  (!aid b z. ml.ml_alloca = SOME (Allocation aid) /\ sites aid = SOME (b,z) ==>
     a + addr_space_word_scale space <= b + z) ==>
  le_location_range sites ml a (addr_space_word_scale space)
Proof
  strip_tac >> Cases_on `ml.ml_offset` >> Cases_on `ml.ml_size` >>
  Cases_on `ml.ml_alloca` >> gvs[le_key_address_at_def, le_location_range_def] >>
  rename1 `ml.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  gvs[le_key_address_at_def, le_location_range_def, AllCaseEqs()] >>
  PairCases_on `p` >> fs[] >> decide_tac
QED

Theorem le_site_nonalias_ranges:
  wf_alias_sets aliases /\ ~ma_may_alias aliases rd wr /\
  le_location_range sites rd a n /\ le_location_range sites wr b m /\
  0 < n /\ 0 < m /\
  (!aid bid x z y w.
     rd.ml_alloca = SOME (Allocation aid) /\ wr.ml_alloca = SOME (Allocation bid) /\
     aid <> bid /\ sites aid = SOME (x,z) /\ sites bid = SOME (y,w) ==>
     regions_disjoint (x,z) (y,w)) ==>
  regions_disjoint (a,n) (b,m)
Proof
  strip_tac >>
  `~may_overlap rd wr` by metis_tac[ma_may_alias_iff] >>
  `rd.ml_size <> SOME 0 /\ wr.ml_size <> SOME 0` by
    fs[le_location_range_def] >>
  Cases_on `rd.ml_alloca` >-
    (Cases_on `wr.ml_alloca` >-
       (Cases_on `rd.ml_offset` >> Cases_on `wr.ml_offset` >>
        gvs[may_overlap_def, le_location_range_def, LET_THM, regions_disjoint_def] >>
        res_tac >> decide_tac) >>
     fs[may_overlap_def]) >>
  Cases_on `wr.ml_alloca` >- fs[may_overlap_def] >>
  rename1 `rd.ml_alloca = SOME ralloc` >>
  rename1 `wr.ml_alloca = SOME walloc` >>
  Cases_on `ralloc` >> Cases_on `walloc` >>
  rename1 `rd.ml_alloca = SOME (Allocation rid)` >>
  rename1 `wr.ml_alloca = SOME (Allocation wid)` >>
  Cases_on `rid = wid` >-
    (Cases_on `rd.ml_offset` >> Cases_on `wr.ml_offset` >>
     gvs[may_overlap_def, le_location_range_def, LET_THM, regions_disjoint_def] >>
     res_tac >> decide_tac) >>
  gvs[le_location_range_def, regions_disjoint_def] >> res_tac >> gvs[] >> decide_tac
QED

Theorem le_fixed_range_key_address:
  le_location_range sites ml (w2n (w:256 word)) (addr_space_word_scale space) /\
  ml_is_fixed ml ==>
  le_key_address_at sites space (LK_Loc ml) s = SOME (w2n w)
Proof
  strip_tac >>
  Cases_on `ml.ml_offset` >> Cases_on `ml.ml_size` >> fs[ml_is_fixed_def] >>
  Cases_on `ml.ml_alloca`
  >- gvs[le_location_range_def, le_key_address_at_def, w2n_lt] >>
  rename1 `ml.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  gvs[le_location_range_def] >> metis_tac[le_key_address_at_bound_location]
QED

Triviality le_untracked_root_congruent:
  (!v. bp_get_ptrs bp v <> [] ==> dfg_get_def left v = dfg_get_def right v) ==>
  bp_may_include_untracked_root left bp visited x =
  bp_may_include_untracked_root right bp visited x
Proof
  strip_tac >>
  qsuff_tac `!m visited x. m = CARD (FDOM left.dfg_defs DIFF set visited) ==>
    bp_may_include_untracked_root left bp visited x =
    bp_may_include_untracked_root right bp visited x` >- metis_tac[] >>
  completeInduct_on `m` >> rpt gen_tac >> strip_tac >>
  Cases_on `MEM x visited` >- (ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >> simp[]) >>
  Cases_on `bp_get_ptrs bp x = []`
  >- (ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >> simp[]) >>
  `dfg_get_def left x = dfg_get_def right x` by metis_tac[] >>
  Cases_on `dfg_get_def right x`
  >- (ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >> simp[]) >>
  rename1 `dfg_get_def right x = SOME inst` >>
  `dfg_get_def left x = SOME inst` by metis_tac[] >>
  `x IN FDOM left.dfg_defs` by
    (qpat_assum `dfg_get_def left x = SOME inst` mp_tac >>
     PURE_REWRITE_TAC [dfgDefsTheory.dfg_get_def_def, FLOOKUP_DEF] >>
     Cases_on `x IN FDOM left.dfg_defs` >> simp[]) >>
  `!y. bp_may_include_untracked_root left bp (x::visited) y =
       bp_may_include_untracked_root right bp (x::visited) y` by
    (`CARD (FDOM left.dfg_defs DIFF set (x::visited)) < m` by
       (gvs[Excl "CARD_DIFF"] >> irule CARD_PSUBSET >> simp[FINITE_DIFF] >>
        simp[PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> qexists_tac `x` >> simp[]) >>
     first_x_assum drule >> simp[Excl "CARD_DIFF"]) >>
  ONCE_REWRITE_TAC [bp_may_include_untracked_root_def] >>
  asm_rewrite_tac[optionTheory.option_case_def, LET_THM] >>
  CONV_TAC (DEPTH_CONV BETA_CONV) >>
  Cases_on `inst.inst_opcode` >> ASM_REWRITE_TAC [opcode_case_def] >>
  simp[listTheory.EXISTS_MEM] >>
  Cases_on `inst.inst_operands` >> simp[] >>
  Cases_on `h` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem le_segment_root_operand:
  (bp_segment_from_ops dfg bp ops).ml_alloca = SOME (Allocation aid) ==>
  ?v off. ops.iao_ofst = Var v /\
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
    ~bp_may_include_untracked_root dfg bp [] v
Proof
  Cases_on `ops.iao_ofst` >>
  simp[bp_segment_from_ops_def, ml_undefined_def] >>
  rename1 `ops.iao_ofst = Var v` >> Cases_on `bp_ptr_from_op bp (Var v)` >> simp[] >>
  Cases_on `x` >> Cases_on `bp_may_include_untracked_root dfg bp [] v` >> simp[]
QED

Theorem le_operand_memloc_allocation:
  (operand_to_memloc dfg bp space op).ml_alloca = SOME (Allocation aid) ==>
  ?v off. op = Var v /\
    bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
    ~bp_may_include_untracked_root dfg bp [] v
Proof
  Cases_on `op` >> simp[operand_to_memloc_def, ml_undefined_def] >>
  strip_tac >> drule le_segment_root_operand >> simp[]
QED

Theorem le_segment_tracked_defs_congruent:
  (!v. bp_get_ptrs bp v <> [] ==> dfg_get_def left v = dfg_get_def right v) ==>
  bp_segment_from_ops left bp ops = bp_segment_from_ops right bp ops
Proof
  strip_tac >> drule le_untracked_root_congruent >> strip_tac >>
  Cases_on `ops.iao_ofst` >> simp[bp_segment_from_ops_def]
QED

Theorem le_configured_read_key_address_at:
  MEM (inst.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)] /\
  inst.inst_operands = [addr] /\ eval_operand (norm addr) s = SOME w /\
  (ml_is_fixed (bp_get_read_location dfg bp inst space) ==>
   le_location_range sites (bp_get_read_location dfg bp inst space)
     (w2n w) (addr_space_word_scale space)) ==>
  le_key_address_at sites space (load_get_read_key dfg bp space norm inst) s =
  SOME (w2n w)
Proof
  strip_tac >> simp[load_get_read_key_def] >>
  Cases_on `use_memloc_for_read space` >>
  Cases_on `ml_is_fixed (bp_get_read_location dfg bp inst space)` >>
  simp[CONJUNCT1 le_key_address_at_def] >>
  metis_tac[le_fixed_range_key_address]
QED

Theorem le_configured_write_key_address_at:
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
  inst.inst_operands = [addr;value] /\ eval_operand (norm addr) s = SOME w /\
  (ml_is_fixed (bp_get_write_location dfg bp inst space) ==>
   le_location_range sites (bp_get_write_location dfg bp inst space)
     (w2n w) (addr_space_word_scale space)) ==>
  le_key_address_at sites space (load_get_write_key dfg bp space norm inst) s =
  SOME (w2n w)
Proof
  strip_tac >> simp[load_get_write_key_def] >>
  Cases_on `use_memloc_for_write space` >>
  Cases_on `ml_is_fixed (bp_get_write_location dfg bp inst space)` >>
  simp[CONJUNCT1 le_key_address_at_def] >>
  metis_tac[le_fixed_range_key_address]
QED
