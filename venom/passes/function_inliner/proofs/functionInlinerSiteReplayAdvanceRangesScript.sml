Theory functionInlinerSiteReplayAdvanceRanges
Ancestors
  functionInlinerSiteStep functionInlinerSiteRun o1LowerDloadJointRelation
  ptrDiscipline contextCodegenRel venomInst finite_map arithmetic words

Theorem inl_advance_dynamic_ranges_bound:
  inl_dynamic_geometry fl dyn s t ==>
  !b c z. FLOOKUP dyn (b,z) = SOME c ==> b+z < dimword (:256) /\ c+z < dimword (:256)
Proof
  disch_then (assume_tac o CONJUNCT1 o REWRITE_RULE [inl_dynamic_geometry_def]) >>
  rpt gen_tac >> strip_tac >> first_x_assum drule >> strip_tac >>
  metis_tac[w2n_lt, LESS_EQ_LESS_TRANS]
QED

Theorem inl_advance_floor_geometry:
  ld_joint_geometry sites FEMPTY lo owners /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) ==>
  ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY
Proof
  Cases_on `ctx_has_dalloca C` >>
  simp[dyn_floor_def, ld_dyn_floor_ok_def, ld_joint_geometry_def] >>
  metis_tac[LESS_IMP_LESS_OR_EQ]
QED

Theorem inl_advance_memory_injective:
  ld_joint_geometry sites FEMPTY lo owners /\ lo <= dimword (:256) /\
  (ctx_has_dalloca C ==> ld_dyn_floor_ok (dyn_floor C vs) lo sites FEMPTY) /\
  inl_dynamic_geometry (dyn_floor C vs) dyn s t ==>
  !a b a' b'. inl_memory_demand sites dyn lo {} a b /\ inl_memory_demand sites dyn lo {} a' b' ==>
    (a = a' <=> b = b')
Proof
  strip_tac >> drule_all inl_advance_floor_geometry >> strip_tac >>
  rpt gen_tac >> strip_tac >> irule inl_memory_demand_injective >>
  qexistsl_tac [`dyn`, `dyn_floor C vs`, `lo`, `owners`, `sites`] >>
  fs[ld_dyn_floor_ok_def, ld_joint_geometry_def, inl_dynamic_geometry_def] >> metis_tac[]
QED

(* Treat any cut-safe forwarding window before applying this adapter. The
   erased-block access assertion is precisely the uncut-RFP check. *)
Theorem inl_advance_range_demands:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  ((MEM (w2n x,len) (source_memory_write_ranges inst s) /\ mem_write_ops inst = SOME io) \/
   (MEM (w2n x,len) (source_memory_read_ranges inst s) /\ mem_read_ops inst = SOME io)) /\
  io.iao_ofst = op /\ access_ok lo G (fn with fn_blocks := []) inst s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t ==>
  !k mask. k < len /\ w2n x+k NOTIN mask ==>
    inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  disch_then (fn th => MAP_EVERY assume_tac (CONJUNCTS th)) >>
  `~in_revert_forward (fn with fn_blocks := []) s` by simp[in_revert_forward_def, lookup_block_def, listTheory.FIND_thm] >>
  drule inl_advance_dynamic_ranges_bound >> strip_tac >>
  `len = 0 \/ (w2n x = w2n y /\ w2n x + len <= lo) \/
   (?id b c z j. FLOOKUP sites id = SOME (b,c,z) /\ j+len <= z /\ w2n x = b+j /\ w2n y = c+j) \/
   (?b c z j. FLOOKUP dyn (b,z) = SOME c /\ j+len <= z /\ w2n x = b+j /\ w2n y = c+j)` by
    (irule inl_access_range >> (conj_tac >- first_assum ACCEPT_TAC) >>
     qexistsl_tac [`B`, `G`, `H`, `fl`, `fn with fn_blocks := []`, `inst`, `io`, `op`, `owners`, `s`] >>
     fs[ld_joint_geometry_def] >> metis_tac[]) >>
  rpt gen_tac >> strip_tac >> irule inl_range_demands >>
  (conj_tac >- first_assum ACCEPT_TAC) >>
  qexists_tac `len` >> asm_rewrite_tac[] >> metis_tac[]
QED

Theorem inl_advance_direction_demands:
  inl_value_agree sites dyn (op_prov H op) (op_prov G op) {} x y /\
  MEM (w2n x,len) ((if wr then source_memory_write_ranges else source_memory_read_ranges) inst s) /\
  (if wr then mem_write_ops else mem_read_ops) inst = SOME io /\
  io.iao_ofst = op /\ access_ok lo G (fn with fn_blocks := []) inst s /\
  occurrence_env_ok fl B owners H G /\ ld_joint_erasure sites B /\
  ld_joint_geometry sites FEMPTY lo owners /\ inl_dynamic_geometry fl dyn s t ==>
  !k mask. k < len /\ w2n x+k NOTIN mask ==>
    inl_memory_demand sites dyn lo mask (w2n x+k) (w2n y+k)
Proof
  Cases_on `wr` >> simp_tac bool_ss [] >> metis_tac[inl_advance_range_demands]
QED
