Theory o2DseOneStore
Ancestors
  deadStoreElimStoreSteps deadStoreElimPending deadStoreElimLocations
  deadStoreElimLiveness deadStoreElimDefs basePtrProofs basePtrDefs
  memLocDefs venomMemDefs venomLayout venomState venomInst
  ptrDiscipline codegenRel finite_map words arithmetic list

(* The dynamic case uses the base word's canonical natural representative
   and the size operand evaluated before the allocating instruction. *)
Definition dse_root_region_def:
  dse_root_region h s root_event aid b sz <=>
    bp_root_base h s root_event aid b /\
    case root_event of
      NONE => FLOOKUP s.vs_allocas aid = SOME (b,sz)
    | SOME i =>
        b < dimword (:256) /\
        ?root pre size_op size_word.
          EL i h = (root,pre) /\
          eval_operand size_op pre = SOME size_word /\
          (root.inst_opcode = DALLOCA /\ root.inst_operands = [size_op] /\
           sz = ceil32 (w2n size_word) \/
           ?base_op out next.
             root.inst_opcode = BUMP /\ root.inst_operands = [base_op;size_op] /\
             root.inst_outputs = [out;next] /\ out <> next /\
             sz = w2n size_word)
End

Definition dse_region_matches_history_def:
  dse_region_matches_history h events loc s addr len <=>
    (!n. loc.ml_size = SOME n ==> len <= n) /\
    (len <> 0 ==>
      case loc.ml_alloca of
        NONE => (!off. loc.ml_offset = SOME off ==> addr = off)
      | SOME (Allocation aid) =>
          ?b sz. dse_root_region h s (events aid) aid b sz /\
            b <= addr /\ addr + len <= b + sz /\
            (!off. loc.ml_offset = SOME off ==> addr = b + off))
End

Definition bp_ptr_sound_history_def:
  bp_ptr_sound_history h origins bp s <=>
    !v. bp_get_ptrs bp v <> [] /\ IS_SOME (lookup_var v s) ==>
      ?aid off b sz delta.
        MEM (Ptr (Allocation aid) off) (bp_get_ptrs bp v) /\
        dse_root_region h s (origins v) aid b sz /\
        (IS_SOME off ==> off = SOME delta) /\
        lookup_var v s = SOME (n2w (b + delta))
End

Definition dse_operand_event_def:
  dse_operand_event origins (Var v) = origins v /\
  dse_operand_event origins (Lit w) = NONE /\
  dse_operand_event origins (Label l) = NONE
End

Definition bp_accesses_in_own_alloca_history_def:
  bp_accesses_in_own_alloca_history h origins bp inst s <=>
    !sp ops aid off b sz w size_op n.
      bp_access_ops sp inst ops /\
      bp_ptr_from_op bp ops.iao_ofst = SOME (Ptr (Allocation aid) off) /\
      dse_root_region h s (dse_operand_event origins ops.iao_ofst) aid b sz /\
      eval_operand ops.iao_ofst s = SOME w /\
      ops.iao_max_size = SOME size_op /\
      eval_operand size_op s = SOME n /\ n <> 0w ==>
      b <= w2n w /\ w2n w + w2n n <= b + sz /\
      (!k. off = SOME k ==> w2n w = b + k)
End

Theorem dse_root_region_static[local,simp]:
  dse_root_region h s NONE aid b sz <=>
  FLOOKUP s.vs_allocas aid = SOME (b,sz)
Proof
  simp[dse_root_region_def, bp_root_base_def] >> metis_tac[]
QED

Theorem dse_region_matches_history_static:
  dse_region_matches_history h (K NONE) loc s addr len <=>
  dse_region_matches loc s addr len
Proof
  Cases_on `loc.ml_alloca` >>
  simp[dse_region_matches_history_def, dse_region_matches_def] >>
  rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >> simp[]
QED

Theorem bp_ptr_sound_history_static:
  bp_ptr_sound_history h (K NONE) bp s <=> bp_ptr_sound bp s
Proof
  simp[bp_ptr_sound_history_def, bp_ptr_sound_def] >> eq_tac
  >- (rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
      qexists_tac `Ptr (Allocation aid) off` >>
      Cases_on `off` >> gvs[ptr_matches_var_def] >> metis_tac[]) >>
  rpt strip_tac >> first_x_assum drule_all >> strip_tac >>
  Cases_on `p` >> rename1 `Ptr alloc off` >> Cases_on `alloc` >>
  Cases_on `off` >> fs[ptr_matches_var_def]
  >- (rename1 `FLOOKUP s.vs_allocas aid = SOME (b,sz)` >>
      qexistsl_tac [`aid`, `NONE`, `b`, `sz`, `delta`] >> simp[]) >>
  rename1 `MEM (Ptr (Allocation aid) (SOME k)) _` >>
  rename1 `FLOOKUP s.vs_allocas aid = SOME (b,sz)` >>
  qexistsl_tac [`aid`, `SOME k`, `b`, `sz`, `k`] >> simp[]
QED

Theorem dse_operand_event_static[local,simp]:
  dse_operand_event (K NONE) op = NONE
Proof
  Cases_on `op` >> simp[dse_operand_event_def]
QED

Theorem bp_accesses_in_own_alloca_history_static:
  bp_accesses_in_own_alloca_history h (K NONE) bp inst s <=>
  bp_accesses_in_own_alloca bp inst s
Proof
  simp[bp_accesses_in_own_alloca_history_def, bp_accesses_in_own_alloca_def]
QED

Theorem dse_mstore_access_bound_history[local]:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\
  bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off) /\
  dse_root_region h s (origins v) aid b sz /\
  bp_accesses_in_own_alloca_history h origins bp inst s ==>
  b <= w2n a /\ w2n a + 32 <= b + sz /\
  (!k. off = SOME k ==> w2n a = b + k)
Proof
  strip_tac >>
  qpat_x_assum `bp_accesses_in_own_alloca_history _ _ _ _ _` mp_tac >>
  rewrite_tac[bp_accesses_in_own_alloca_history_def] >>
  disch_then (qspecl_then [`AddrSp_Memory`,
    `<|iao_ofst := Var v; iao_size := SOME (Lit 32w);
       iao_max_size := SOME (Lit 32w)|>`, `aid`, `off`, `b`, `sz`,
    `a`, `Lit 32w`, `32w`] mp_tac) >>
  `w2n (32w:bytes32) = 32 /\ (32w:bytes32) <> 0w` by
    (simp[dimword_def] >> CONV_TAC (DEPTH_CONV fcpLib.INDEX_CONV) >> EVAL_TAC) >>
  simp[bp_access_ops_def, mem_write_ops_def, dse_operand_event_def,
       eval_operand_def, Excl "w2n_n2w"] >>
  fs[eval_operand_def]
QED

Theorem dse_mstore_access_bound_from_provenance:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\ eval_operand value s = SOME w /\
  ~in_revert_forward fn s /\ access_ok lo G fn inst s /\
  FLOOKUP G v = SOME (b,sz) ==>
  b <= w2n a /\ w2n a + 32 <= b + sz
Proof
  strip_tac >>
  qpat_x_assum `access_ok _ _ _ _ _` mp_tac >>
  simp[access_ok_def, source_memory_write_ranges_def,
       fixed_source_write_range_def, mem_write_ops_def, op_prov_def] >>
  strip_tac >> gvs[]
QED

Theorem dse_root_region_base_unique[local]:
  dse_root_region h s root_event aid b sz /\
  dse_root_region h s root_event aid c n ==> b = c
Proof
  Cases_on `root_event` >- (simp[] >> strip_tac >> gvs[]) >>
  strip_tac >> rename1 `dse_root_region h s (SOME i) aid b sz` >>
  `b < dimword (:256) /\ c < dimword (:256) /\
   bp_dynamic_root_event h i aid b /\ bp_dynamic_root_event h i aid c` by
    fs[dse_root_region_def, bp_root_base_def] >>
  qpat_x_assum `bp_dynamic_root_event h i aid b` mp_tac >>
  qpat_x_assum `bp_dynamic_root_event h i aid c` mp_tac >>
  simp[bp_dynamic_root_event_def] >> rpt strip_tac >> gvs[LESS_MOD]
QED

Theorem dse_region_matches_history_contains[local]:
  completely_contains outer inner /\
  dse_region_matches_history h events outer s a n /\
  dse_region_matches_history h events inner s b m /\
  outer.ml_size = SOME n /\
  inner.ml_size = SOME m /\ 0 < m ==>
  a <= b /\ b + m <= a + n
Proof
  simp[completely_contains_def, dse_region_matches_history_def] >>
  rpt strip_tac >> gvs[] >>
  Cases_on `outer.ml_offset` >> Cases_on `inner.ml_offset` >> gvs[] >>
  `n <> 0` by decide_tac >>
  gvs[] >>
  Cases_on `inner.ml_alloca` >> gvs[] >>
  rename1 `inner.ml_alloca = SOME alloc` >> Cases_on `alloc` >> gvs[] >>
  imp_res_tac dse_root_region_base_unique >> decide_tac
QED

Theorem dse_mstore_write_region_history[local]:
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\
  bp_ptr_sound_history h origins bp s /\
  bp_accesses_in_own_alloca_history h origins bp inst s /\
  loc = bp_get_write_location dfg bp inst AddrSp_Memory /\
  loc.ml_alloca = SOME (Allocation aid) /\ events aid = origins v ==>
  loc.ml_size = SOME 32 /\
  dse_region_matches_history h events loc s (w2n a) 32
Proof
  strip_tac >>
  `w2n (32w:bytes32) = 32` by
    (simp[dimword_def] >> CONV_TAC (DEPTH_CONV fcpLib.INDEX_CONV) >> EVAL_TAC) >>
  `loc = bp_segment_from_ops dfg bp
     <|iao_ofst := Var v; iao_size := SOME (Lit 32w);
       iao_max_size := SOME (Lit 32w)|>` by
    (`inst.inst_opcode IN {MSTORE; MSTORE8; ISTORE}` by simp[] >>
     drule_all dse_mstore_write_location >>
     disch_then (qspecl_then [`bp`, `dfg`] mp_tac) >> simp[]) >>
  qpat_x_assum `loc = bp_get_write_location _ _ _ _` (K ALL_TAC) >>
  Cases_on `bp_may_include_untracked_root dfg bp [] v` >>
  Cases_on `bp_ptr_from_op bp (Var v)` >>
  fs[bp_segment_from_ops_def, Excl "w2n_n2w"] >>
  rename1 `bp_ptr_from_op bp (Var v) = SOME p` >>
  Cases_on `p` >> rename1 `Ptr alloc off` >> Cases_on `alloc` >>
  gvs[dse_region_matches_history_def, Excl "w2n_n2w"] >>
  qpat_x_assum `bp_ptr_from_op _ _ = _` mp_tac >>
  Cases_on `bp_get_ptrs bp v` >> simp[bp_ptr_from_op_def] >>
  rename1 `bp_get_ptrs bp v = p::ps` >>
  Cases_on `ps` >> simp[] >> strip_tac >> gvs[] >>
  fs[bp_ptr_sound_history_def, eval_operand_def] >>
  first_x_assum (qspec_then `v` mp_tac) >> simp[] >> strip_tac >>
  `bp_ptr_from_op bp (Var v) = SOME (Ptr (Allocation aid) off)` by
    simp[bp_ptr_from_op_def] >>
  drule_all (SRULE [eval_operand_def] dse_mstore_access_bound_history) >>
  metis_tac[]
QED

(* The history choice for a root ID is shared by the entries at this cut. *)
Definition dse_pending_at_history_def:
  dse_pending_at_history h events cfg bp fn bb idx P s <=>
    EVERY (\(loc,(a,n)). ml_is_fixed loc /\ loc.ml_size = SOME n /\
      0 < n /\ dse_region_matches_history h events loc s a n /\
      dse_suffix_dead cfg FEMPTY bp loc AddrSp_Memory fn bb idx) P
End

Theorem dse_region_matches_history_memory_write[local,simp]:
  dse_region_matches_history h events loc
    (write_memory_with_expansion a bytes s) addr len <=>
  dse_region_matches_history h events loc s addr len
Proof
  Cases_on `loc.ml_alloca` >> simp[dse_region_matches_history_def] >>
  rename1 `loc.ml_alloca = SOME alloc` >> Cases_on `alloc` >>
  simp[dse_root_region_def, bp_root_base_def, write_memory_with_expansion_def]
QED

Theorem dse_mstore_pending_insert_step_history:
  dse_pending_at_history h events cfg bp fn bb idx P s /\
  EL idx bb.bb_instructions = inst /\
  inst.inst_opcode = MSTORE /\ inst.inst_operands = [Var v;value] /\
  eval_operand (Var v) s = SOME a /\
  bp_ptr_sound_history h origins bp s /\
  bp_accesses_in_own_alloca_history h origins bp inst s /\
  LENGTH bytes = 32 /\
  loc = bp_get_write_location (dfg_build_function fn) bp inst AddrSp_Memory /\
  loc.ml_alloca = SOME (Allocation aid) /\
  origins v = SOME i /\ events aid = SOME i /\
  ml_is_fixed loc /\
  dse_suffix_dead cfg FEMPTY bp loc AddrSp_Memory fn bb (SUC idx) ==>
  dse_pending_at_history h events cfg bp fn bb (SUC idx)
    ((loc,(w2n a,LENGTH bytes))::
      FILTER (\(old,(b,m)). ~(w2n a <= b /\ b+m <= w2n a+LENGTH bytes)) P)
    (write_memory_with_expansion (w2n a) bytes s)
Proof
  strip_tac >>
  `events aid = origins v` by simp[] >>
  drule_all dse_mstore_write_region_history >> strip_tac >>
  qpat_x_assum `loc = bp_get_write_location _ _ _ _` (assume_tac o SYM) >>
  rewrite_tac[dse_pending_at_history_def, EVERY_DEF] >>
  conj_tac >- simp[] >>
  simp[EVERY_MEM, MEM_FILTER, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `dse_pending_at_history _ _ _ _ _ _ _ _ _` mp_tac >>
  simp[dse_pending_at_history_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  disch_then drule >> strip_tac >> simp[] >>
  irule dse_suffix_dead_step >> simp[] >>
  strip_tac >> rename1 `MEM (old,b,m) P` >>
  `completely_contains loc old` by (fs[dse_inst_clobbers_def] >> metis_tac[]) >>
  drule_all dse_region_matches_history_contains >> simp[]
QED
