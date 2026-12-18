Theory cseLocationProps
Ancestors availExprDefs basePtrDefs memLocDefs venomMemDefs venomState venomEffects
  loadElimBPEmpty loadElimKeyReadOperational loadElimRetainedStore
  loadElimNoWriteRead loadElimKeyRead venomExecSemantics venomInst words
  codegenRel stepWriteFootprintBase loadElimMemoryRel
Libs BasicProvers

Theorem cse_absolute_segment_fields_optional[local]:
 (!v. bp_get_ptrs bp v = []) /\
 eval_operand access.iao_ofst s = SOME offset /\
 (!op. access.iao_size = SOME op ==> eval_operand op s = SOME sz) ==>
 (bp_segment_from_ops dfg bp access).ml_alloca = NONE /\
 (!n. (bp_segment_from_ops dfg bp access).ml_offset = SOME n ==> n = w2n offset) /\
 (!n. (bp_segment_from_ops dfg bp access).ml_size = SOME n ==> n = w2n sz)
Proof
 strip_tac >>
 `!op. bp_ptr_from_op bp op = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
 Cases_on `access.iao_size` >-
   (Cases_on `access.iao_ofst` >> gvs[bp_segment_from_ops_def, ml_undefined_def, eval_operand_def]) >>
 Cases_on `access.iao_ofst` >> Cases_on `x` >>
 gvs[bp_segment_from_ops_def, ml_undefined_def, eval_operand_def]
QED

Theorem cse_absolute_segment_fields:
 (!v. bp_get_ptrs bp v = []) /\
 eval_operand access.iao_ofst s = SOME offset /\
 access.iao_size = SOME size_op /\ eval_operand size_op s = SOME sz ==>
 (bp_segment_from_ops dfg bp access).ml_alloca = NONE /\
 (!n. (bp_segment_from_ops dfg bp access).ml_offset = SOME n ==> n = w2n offset) /\
 (!n. (bp_segment_from_ops dfg bp access).ml_size = SOME n ==> n = w2n sz)
Proof
 strip_tac >> mp_tac (SPEC_ALL cse_absolute_segment_fields_optional) >> simp[]
QED

Theorem cse_absolute_nonoverlap_disjoint:
 a.ml_alloca = NONE /\ b.ml_alloca = NONE /\
 (!n. a.ml_offset = SOME n ==> n = x) /\
 (!n. b.ml_offset = SOME n ==> n = y) /\
 (!n. a.ml_size = SOME n ==> n = m) /\
 (!n. b.ml_size = SOME n ==> n = k) /\
 ~may_overlap a b ==>
 regions_disjoint (x,m) (y,k)
Proof
 strip_tac >> Cases_on `a.ml_offset` >> Cases_on `b.ml_offset` >>
 Cases_on `a.ml_size` >> Cases_on `b.ml_size` >>
 gvs[may_overlap_def, regions_disjoint_def] >> decide_tac
QED

Theorem cse_absolute_segments_disjoint:
 (!v. bp_get_ptrs bp v = []) /\
 eval_operand a.iao_ofst s = SOME x /\
 a.iao_size = SOME p /\ eval_operand p s = SOME m /\
 eval_operand b.iao_ofst t = SOME y /\
 b.iao_size = SOME q /\ eval_operand q t = SOME k /\
 ~may_overlap (bp_segment_from_ops dfg bp a) (bp_segment_from_ops dfg bp b) ==>
 regions_disjoint (w2n x,w2n m) (w2n y,w2n k)
Proof
 strip_tac >> irule cse_absolute_nonoverlap_disjoint >>
 qexistsl [`bp_segment_from_ops dfg bp a`, `bp_segment_from_ops dfg bp b`] >>
 simp[] >>
 drule_all_then strip_assume_tac cse_absolute_segment_fields >>
 metis_tac[cse_absolute_segment_fields]
QED

Theorem cse_retained_location_nonoverlap:
 MEM (eff,space) avail_loc_spaces /\
 eff IN write_effects inst.inst_opcode /\
 ~avail_loc_conflict ctx inst src /\
 (bp_get_write_location ctx.ac_dfg ctx.ac_bp inst space).ml_size <> SOME 0 ==>
 ~may_overlap (bp_get_write_location ctx.ac_dfg ctx.ac_bp inst space)
              (bp_get_read_location ctx.ac_dfg ctx.ac_bp src space) /\
 ~may_overlap (bp_get_write_location ctx.ac_dfg ctx.ac_bp inst space)
              (bp_get_write_location ctx.ac_dfg ctx.ac_bp src space)
Proof
 simp[avail_loc_conflict_def, listTheory.EXISTS_MEM] >> strip_tac >>
 qpat_x_assum `!pair. _` (qspec_then `(eff,space)` mp_tac) >> simp[]
QED

Theorem cse_absolute_slot_location_nonempty[local]:
 (!v. bp_get_ptrs bp v = []) ==>
 (bp_segment_from_ops dfg bp
    <|iao_ofst := op; iao_size := SOME (Lit 1w);
      iao_max_size := SOME (Lit 1w)|>).ml_size <> SOME 0
Proof
 strip_tac >>
 `bp_ptr_from_op bp op = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
 Cases_on `op` >> gvs[bp_segment_from_ops_def, ml_undefined_def]
QED

Theorem cse_slot_location[local]:
 MEM (space,load,store,eff)
   [(AddrSp_Storage,SLOAD,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TLOAD,TSTORE,Eff_TRANSIENT)] /\
 ((src.inst_opcode = load /\ src.inst_operands = [slot_op]) \/
  (src.inst_opcode = store /\ ?value. src.inst_operands = [slot_op;value])) ==>
 MEM (bp_segment_from_ops dfg bp
        <|iao_ofst := slot_op; iao_size := SOME (Lit 1w);
          iao_max_size := SOME (Lit 1w)|>)
   [bp_get_read_location dfg bp src space; bp_get_write_location dfg bp src space]
Proof
 strip_tac >> gvs[bp_get_read_location_def, bp_get_write_location_def,
                  mem_read_ops_def, mem_write_ops_def, is_raw_fmp_opcode_def,
                  read_effects_def, write_effects_def, addr_space_word_scale_def]
QED

Theorem cse_absolute_slots_distinct[local]:
 (!v. bp_get_ptrs ctx.ac_bp v = []) /\
 MEM (space,load,inst.inst_opcode,eff)
   [(AddrSp_Storage,SLOAD,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TLOAD,TSTORE,Eff_TRANSIENT)] /\
 MEM (bp_segment_from_ops ctx.ac_dfg ctx.ac_bp
        <|iao_ofst := slot_op; iao_size := SOME (Lit 1w);
          iao_max_size := SOME (Lit 1w)|>)
   [bp_get_read_location ctx.ac_dfg ctx.ac_bp src space;
    bp_get_write_location ctx.ac_dfg ctx.ac_bp src space] /\
 inst.inst_operands = [write_op;value] /\
 eval_operand slot_op u = SOME x /\ eval_operand write_op s = SOME y /\
 ~avail_loc_conflict ctx inst src ==>
 x <> y
Proof
 strip_tac >>
 `MEM (eff,space) avail_loc_spaces /\ eff IN write_effects inst.inst_opcode /\
  addr_space_word_scale space = 1 /\
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)]` by
   gvs[avail_loc_spaces_def, venomEffectsTheory.write_effects_def, addr_space_word_scale_def] >>
 drule_all le_configured_write_location >> strip_tac >>
 `(bp_get_write_location ctx.ac_dfg ctx.ac_bp inst space).ml_size <> SOME 0` by
   simp[cse_absolute_slot_location_nonempty] >>
 drule_all cse_retained_location_nonoverlap >> strip_tac >>
 `regions_disjoint (w2n y,w2n (1w:bytes32)) (w2n x,w2n (1w:bytes32))` by
   (irule (Q.INST [`bp` |-> `ctx.ac_bp`, `dfg` |-> `ctx.ac_dfg`,
      `a` |-> `<|iao_ofst := write_op; iao_size := SOME (Lit 1w); iao_max_size := SOME (Lit 1w)|>`,
      `b` |-> `<|iao_ofst := slot_op; iao_size := SOME (Lit 1w); iao_max_size := SOME (Lit 1w)|>`,
      `p` |-> `Lit 1w`, `q` |-> `Lit 1w`, `s` |-> `s`, `t` |-> `u`]
      cse_absolute_segments_disjoint) >>
    simp[eval_operand_def] >>
    qexistsl [`ctx`, `s`, `slot_op`, `u`, `write_op`] >> gvs[]) >>
 strip_tac >> gvs[regions_disjoint_def]
QED

Theorem cse_slot_write_location[local]:
 MEM (space,store,eff)
   [(AddrSp_Storage,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TSTORE,Eff_TRANSIENT)] /\
 eff IN write_effects inst.inst_opcode /\ inst.inst_opcode <> store ==>
 bp_get_write_location dfg bp inst space = ml_undefined
Proof
 strip_tac >> Cases_on `inst.inst_opcode` >>
 gvs[venomEffectsTheory.write_effects_def, empty_effects_def,
     bp_get_write_location_def]
QED

Theorem cse_retained_slot_writer[local]:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 MEM (space,load,store,eff)
   [(AddrSp_Storage,SLOAD,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TLOAD,TSTORE,Eff_TRANSIENT)] /\
 MEM (bp_segment_from_ops actx.ac_dfg actx.ac_bp
        <|iao_ofst := slot_op; iao_size := SOME (Lit 1w);
          iao_max_size := SOME (Lit 1w)|>)
   [bp_get_read_location actx.ac_dfg actx.ac_bp src space;
    bp_get_write_location actx.ac_dfg actx.ac_bp src space] /\
 eff IN write_effects inst.inst_opcode /\
 ~avail_loc_conflict actx inst src ==>
 inst.inst_opcode = store
Proof
 strip_tac >> spose_not_then assume_tac >>
 `MEM (space,store,eff)
   [(AddrSp_Storage,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TSTORE,Eff_TRANSIENT)]` by gvs[] >>
 drule_all cse_slot_write_location >> strip_tac >>
 `MEM (eff,space) avail_loc_spaces` by gvs[avail_loc_spaces_def] >>
 `(bp_get_write_location actx.ac_dfg actx.ac_bp inst space).ml_size <> SOME 0` by
   simp[ml_undefined_def] >>
 drule_all cse_retained_location_nonoverlap >>
 qpat_x_assum `MEM (bp_segment_from_ops _ _ _) _` mp_tac >> simp[] >>
 strip_tac >>
 qpat_x_assum `bp_segment_from_ops _ _ _ = _` (fn th =>
   simp[GSYM th, may_overlap_def, ml_undefined_def, cse_absolute_slot_location_nonempty])
QED

Theorem cse_slot_store_operands[local]:
 (inst.inst_opcode = SSTORE \/ inst.inst_opcode = TSTORE) /\
 step_inst fuel ctx inst s = OK t ==>
 ?addr value w. inst.inst_operands = [addr;value] /\ eval_operand addr s = SOME w
Proof
 strip_tac >> qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
 gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_write2_def,
     AllCaseEqs()] >> metis_tac[]
QED

Theorem cse_disjoint_unit_slots[local]:
 a <> b ==> regions_disjoint (a,1) (b,1)
Proof
 simp[regions_disjoint_def] >> decide_tac
QED

Theorem cse_retained_slot_step:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 MEM (space,load,store,eff)
   [(AddrSp_Storage,SLOAD,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TLOAD,TSTORE,Eff_TRANSIENT)] /\
 ((src.inst_opcode = load /\ src.inst_operands = [slot_op]) \/
  (src.inst_opcode = store /\ ?value. src.inst_operands = [slot_op;value])) /\
 eval_operand slot_op u = SOME x /\
 ~avail_loc_conflict actx inst src /\ step_inst fuel ctx inst s = OK t ==>
 le_read_address space (w2n x) t = le_read_address space (w2n x) s
Proof
 DISCH_THEN (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) >>
 Cases_on `eff IN write_effects inst.inst_opcode`
 >- (`MEM (bp_segment_from_ops actx.ac_dfg actx.ac_bp
            <|iao_ofst := slot_op; iao_size := SOME (Lit 1w);
              iao_max_size := SOME (Lit 1w)|>)
        [bp_get_read_location actx.ac_dfg actx.ac_bp src space;
         bp_get_write_location actx.ac_dfg actx.ac_bp src space]` by
       metis_tac[cse_slot_location] >>
     qpat_x_assum `(_ /\ _) \/ (_ /\ _)` kall_tac >>
     drule_all cse_retained_slot_writer >> strip_tac >>
     `MEM (inst.inst_opcode,space)
        [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)] /\
      addr_space_word_scale space = 1` by gvs[addr_space_word_scale_def] >>
     `?addr value w. inst.inst_operands = [addr;value] /\
                     eval_operand addr s = SOME w` by
       (irule cse_slot_store_operands >> gvs[] >> metis_tac[]) >>
     `x <> w` by (irule cse_absolute_slots_distinct >> metis_tac[]) >>
     `regions_disjoint (w2n x,1) (w2n w,1)` by
       (irule cse_disjoint_unit_slots >> simp[]) >>
     irule le_store_read_disjoint_step >> simp[w2n_lt] >>
     qexistsl [`addr`, `ctx`, `fuel`, `inst`, `value`, `w`] >>
     gvs[]) >>
 qpat_x_assum `(_ /\ _) \/ (_ /\ _)` kall_tac >> gvs[]
 >- (drule_all le_storage_read_no_write_step >>
     disch_then (qspec_then `w2n x` mp_tac) >> simp[]) >>
 drule_all le_transient_read_no_write_step >>
 disch_then (qspec_then `w2n x` mp_tac) >> simp[]
QED

Theorem cse_fixed_range_member[local]:
 MEM (off,len) (fixed_source_write_range s dst value width) <=>
 eval_operand dst s = SOME (n2w off) /\ IS_SOME (eval_operand value s) /\
 off < dimword (:256) /\ len = width
Proof
 simp[fixed_source_write_range_def] >> every_case_tac >>
 gvs[] >> eq_tac >> strip_tac >> gvs[w2n_lt, w2n_n2w]
QED

Theorem cse_sized_range_member[local]:
 MEM (off,len) (sized_source_write_range s dst src size_op) <=>
 eval_operand dst s = SOME (n2w off) /\ IS_SOME (eval_operand src s) /\
 eval_operand size_op s = SOME (n2w len) /\ off < dimword (:256) /\ len < dimword (:256)
Proof
 simp[sized_source_write_range_def] >> every_case_tac >>
 gvs[] >> eq_tac >> strip_tac >> gvs[w2n_lt, w2n_n2w]
QED

Theorem cse_memory_write_ops[local]:
 inst.inst_opcode <> DRET /\ MEM (off,len) (source_memory_write_ranges inst s) ==>
 ?ops. mem_write_ops inst = SOME ops /\
       eval_operand ops.iao_ofst s = SOME (n2w off) /\
       (!op. ops.iao_size = SOME op ==> eval_operand op s = SOME (n2w len))
Proof
 strip_tac >> Cases_on `inst.inst_opcode` >> gvs[source_memory_write_ranges_def] >>
 namedCases_on `inst.inst_operands` ["", "o1 os1"] >> gvs[] >>
 namedCases_on `os1` ["", "o2 os2"] >> gvs[] >>
 namedCases_on `os2` ["", "o3 os3"] >>
 gvs[mem_write_ops_def, cse_fixed_range_member, eval_operand_def] >>
 namedCases_on `os3` ["", "o4 os4"] >>
 gvs[cse_sized_range_member] >>
 namedCases_on `os4` ["", "o5 os5"] >>
 Cases_on `eval_operand o1 s` >> gvs[cse_sized_range_member] >>
 namedCases_on `os5` ["", "o6 os6"] >> gvs[] >>
 every_case_tac >> gvs[]
QED

Theorem cse_memory_write_segment[local]:
 mem_write_ops inst = SOME ops ==>
 Eff_MEMORY IN write_effects inst.inst_opcode /\
 bp_get_write_location dfg bp inst AddrSp_Memory = bp_segment_from_ops dfg bp ops
Proof
 Cases_on `inst.inst_opcode` >>
 simp[mem_write_ops_def, bp_get_write_location_def, is_raw_fmp_opcode_def,
      venomEffectsTheory.write_effects_def, empty_effects_def, all_effects_def]
QED

Theorem cse_memory_write_range_fields[local]:
 (!v. bp_get_ptrs bp v = []) /\ inst.inst_opcode <> DRET /\
 MEM (off,len) (source_memory_write_ranges inst s) ==>
 Eff_MEMORY IN write_effects inst.inst_opcode /\
 (bp_get_write_location dfg bp inst AddrSp_Memory).ml_alloca = NONE /\
 (!n. (bp_get_write_location dfg bp inst AddrSp_Memory).ml_offset = SOME n ==> n = off) /\
 (!n. (bp_get_write_location dfg bp inst AddrSp_Memory).ml_size = SOME n ==> n = len)
Proof
 strip_tac >> drule_all cse_memory_write_ops >> strip_tac >>
 drule cse_memory_write_segment >> strip_tac >>
 `off < dimword (:256) /\ len < dimword (:256)` by
   (mp_tac (Q.INST [`inst` |-> `inst`, `s` |-> `s`]
      (SPEC_ALL source_memory_write_ranges_word_bounds)) >>
    simp[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
 qpat_x_assum `!op. ops.iao_size = SOME op ==> _` mp_tac >>
 mp_tac (Q.INST [`access` |-> `ops`, `offset` |-> `n2w off`, `sz` |-> `n2w len`]
   (SPEC_ALL cse_absolute_segment_fields_optional)) >> simp[w2n_n2w]
QED

Theorem cse_dret_no_local_step[local]:
 step_inst_base inst s = OK t ==> inst.inst_opcode <> DRET
Proof
 strip_tac >> strip_tac >>
 qpat_x_assum `step_inst_base _ _ = OK _` mp_tac >>
 simp[step_inst_base_DRET] >> every_case_tac >> gvs[] >>
 pairarg_tac >> simp[]
QED

Theorem cse_retained_memory_write_range[local]:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\ inst.inst_opcode <> DRET /\
 MEM (off,len) (source_memory_write_ranges inst s) /\
 ~avail_loc_conflict actx inst src /\
 MEM loc [bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory;
          bp_get_write_location actx.ac_dfg actx.ac_bp src AddrSp_Memory] /\
 loc.ml_alloca = NONE /\
 (!n. loc.ml_offset = SOME n ==> n = a) /\
 (!n. loc.ml_size = SOME n ==> n = k) ==>
 regions_disjoint (off,len) (a,k)
Proof
 strip_tac >>
 drule_all (Q.INST [`dfg` |-> `actx.ac_dfg`]
   (SPEC_ALL cse_memory_write_range_fields)) >>
 disch_then (qspec_then `actx` strip_assume_tac) >>
 qabbrev_tac `wloc = bp_get_write_location actx.ac_dfg actx.ac_bp inst AddrSp_Memory` >>
 Cases_on `wloc.ml_size = SOME 0` >- fs[regions_disjoint_def] >>
 `MEM (Eff_MEMORY,AddrSp_Memory) avail_loc_spaces` by simp[avail_loc_spaces_def] >>
 `~may_overlap wloc (bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory) /\
  ~may_overlap wloc (bp_get_write_location actx.ac_dfg actx.ac_bp src AddrSp_Memory)` by
   (fs[Abbr `wloc`] >> drule_all cse_retained_location_nonoverlap >> simp[]) >>
 irule cse_absolute_nonoverlap_disjoint >> qexistsl [`wloc`, `loc`] >> gvs[]
QED

Theorem cse_retained_memory_range_step:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 ~avail_loc_conflict actx inst src /\ step_inst fuel ctx inst s = OK t /\
 MEM loc [bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory;
          bp_get_write_location actx.ac_dfg actx.ac_bp src AddrSp_Memory] /\
 loc.ml_alloca = NONE /\
 (!n. loc.ml_offset = SOME n ==> n = a) /\
 (!n. loc.ml_size = SOME n ==> n = k) ==>
 read_memory a k t = read_memory a k s
Proof
 strip_tac >> Cases_on `k = 0` >- simp[read_memory_def] >>
 Cases_on `inst.inst_opcode = INVOKE`
 >- (`loc.ml_size <> SOME 0` by metis_tac[] >>
     `MEM (Eff_MEMORY,AddrSp_Memory) avail_loc_spaces /\
        Eff_MEMORY IN write_effects inst.inst_opcode /\
        bp_get_write_location actx.ac_dfg actx.ac_bp inst AddrSp_Memory = ml_undefined` by
       simp[avail_loc_spaces_def, venomEffectsTheory.write_effects_def, all_effects_def,
            bp_get_write_location_def, is_raw_fmp_opcode_def] >>
     `(bp_get_write_location actx.ac_dfg actx.ac_bp inst AddrSp_Memory).ml_size <> SOME 0` by
       simp[ml_undefined_def] >>
     drule_all cse_retained_location_nonoverlap >>
     gvs[ml_undefined_def, may_overlap_def]) >>
 `step_inst_base inst s = OK t` by fs[step_inst_non_invoke] >>
 drule cse_dret_no_local_step >> strip_tac >>
 irule listTheory.LIST_EQ >> simp[read_memory_length, read_memory_read_byte] >>
 rpt strip_tac >> irule step_inst_base_OK_byte_frame >> qexists_tac `inst` >>
 simp[] >> rpt strip_tac >>
 `regions_disjoint (off,len) (a,k)` by
   (irule cse_retained_memory_write_range >>
    qexistsl [`actx`, `inst`, `loc`, `s`, `src`] >> simp[]) >>
 fs[regions_disjoint_def] >> decide_tac
QED

Theorem cse_retained_memory_segment_step[local]:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 ~avail_loc_conflict actx inst src /\ step_inst fuel ctx inst s = OK t /\
 MEM (bp_segment_from_ops actx.ac_dfg actx.ac_bp access)
   [bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory;
    bp_get_write_location actx.ac_dfg actx.ac_bp src AddrSp_Memory] /\
 eval_operand access.iao_ofst u = SOME a /\
 access.iao_size = SOME size_op /\ eval_operand size_op u = SOME k ==>
 read_memory (w2n a) (w2n k) t = read_memory (w2n a) (w2n k) s
Proof
 strip_tac >>
 irule cse_retained_memory_range_step >>
 qexistsl [`actx`, `ctx`, `fuel`, `inst`,
           `bp_segment_from_ops actx.ac_dfg actx.ac_bp access`, `src`] >> simp[] >>
 mp_tac (Q.INST [`bp` |-> `actx.ac_bp`, `dfg` |-> `actx.ac_dfg`,
                 `s` |-> `u`, `offset` |-> `a`, `sz` |-> `k`]
   (SPEC_ALL cse_absolute_segment_fields)) >> simp[]
QED

Theorem cse_retained_memory_read_step:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 ~avail_loc_conflict actx inst src /\ step_inst fuel ctx inst s = OK t /\
 MEM src.inst_opcode [MLOAD; ILOAD; SHA3; MCOPY] /\
 mem_read_ops src = SOME access /\ eval_operand access.iao_ofst u = SOME a /\
 access.iao_size = SOME size_op /\ eval_operand size_op u = SOME k ==>
 read_memory (w2n a) (w2n k) t = read_memory (w2n a) (w2n k) s
Proof
 strip_tac >> Cases_on `src.inst_opcode = ILOAD`
 >- (`bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory = ml_undefined` by
       simp[bp_get_read_location_def, is_raw_fmp_opcode_def] >>
     irule cse_retained_memory_range_step >>
     qexistsl [`actx`, `ctx`, `fuel`, `inst`, `ml_undefined`, `src`] >>
     simp[ml_undefined_def]) >>
 `bp_get_read_location actx.ac_dfg actx.ac_bp src AddrSp_Memory =
    bp_segment_from_ops actx.ac_dfg actx.ac_bp access` by
   gvs[bp_get_read_location_def, is_raw_fmp_opcode_def, read_effects_def] >>
 irule cse_retained_memory_segment_step >>
 qexistsl [`access`, `actx`, `ctx`, `fuel`, `inst`, `size_op`, `src`, `u`] >> simp[]
QED

Theorem cse_retained_memory_destination_step:
 (!v. bp_get_ptrs actx.ac_bp v = []) /\
 ~avail_loc_conflict actx inst src /\ step_inst fuel ctx inst s = OK t /\
 mem_write_ops src = SOME access /\ eval_operand access.iao_ofst u = SOME a /\
 access.iao_size = SOME size_op /\ eval_operand size_op u = SOME k ==>
 read_memory (w2n a) (w2n k) t = read_memory (w2n a) (w2n k) s
Proof
 strip_tac >> drule cse_memory_write_segment >>
 disch_then (qspecl_then [`actx.ac_dfg`, `actx.ac_bp`] strip_assume_tac) >>
 irule cse_retained_memory_segment_step >>
 qexistsl [`access`, `actx`, `ctx`, `fuel`, `inst`, `size_op`, `src`, `u`] >> simp[]
QED

Theorem cse_direct_write_ranges_congruent:
 MEM src.inst_opcode
   [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY;
    DLOADBYTES; CODECOPY; EXTCODECOPY; MCOPY] ∧
 src.inst_opcode = inst.inst_opcode ∧
 MAP (λop. eval_operand op u) src.inst_operands =
   MAP (λop. eval_operand op s) inst.inst_operands ∧
 MEM (off,len) (source_memory_write_ranges inst s) ⇒
 MEM (off,len) (source_memory_write_ranges src u)
Proof
 strip_tac >> gvs[] >>
 qpat_x_assum `MEM (off,len) (source_memory_write_ranges inst s)` mp_tac >>
 simp[source_memory_write_ranges_def, fixed_source_write_range_def,
      sized_source_write_range_def, AllCaseEqs()] >>
 every_case_tac >> fs[listTheory.MAP_EQ_CONS] >> gvs[]
QED

Theorem cse_retained_direct_write_step:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 ¬avail_loc_conflict actx inst src ∧ step_inst fuel ctx inst s = OK t ∧
 MEM src.inst_opcode
   [MSTORE; MSTORE8; ISTORE; CALLDATACOPY; RETURNDATACOPY;
    DLOADBYTES; CODECOPY; EXTCODECOPY; MCOPY] ∧
 MEM (off,len) (source_memory_write_ranges src u) ⇒
 read_memory off len t = read_memory off len s
Proof
 strip_tac >>
 `src.inst_opcode ≠ DRET` by fs[] >>
 drule_all cse_memory_write_ops >> strip_tac >>
 `∃size_op. ops.iao_size = SOME size_op` by
   (fs[] >> gvs[mem_write_ops_def, AllCaseEqs()]) >>
 `off < dimword (:256) ∧ len < dimword (:256)` by
   (mp_tac (Q.INST [`inst` |-> `src`, `s` |-> `u`]
       (SPEC_ALL source_memory_write_ranges_word_bounds)) >>
    simp[listTheory.EVERY_MEM, pairTheory.FORALL_PROD] >> metis_tac[]) >>
 mp_tac (Q.INST [`actx` |-> `actx`, `src` |-> `src`, `inst` |-> `inst`,
                 `fuel` |-> `fuel`, `ctx` |-> `ctx`, `u` |-> `u`,
                 `s` |-> `s`, `t` |-> `t`, `access` |-> `ops`,
                 `size_op` |-> `size_op`,
                 `a` |-> `n2w off`, `k` |-> `n2w len`]
           cse_retained_memory_destination_step) >>
 simp[w2n_n2w]
QED

Theorem cse_mcopy_self_read:
 (∀v. bp_get_ptrs actx.ac_bp v = []) ∧
 inst.inst_opcode = MCOPY ∧ ¬avail_self_conflict actx inst ∧
 MAP (λop. eval_operand op s) inst.inst_operands = [SOME dst; SOME src; SOME sz] ∧
 step_inst_base inst s = OK t ⇒
 read_memory (w2n src) (w2n sz) t = read_memory (w2n src) (w2n sz) s
Proof
 strip_tac >>
 `∃d p k. inst.inst_operands = [d;p;k] ∧
           eval_operand d s = SOME dst ∧ eval_operand p s = SOME src ∧
           eval_operand k s = SOME sz` by fs[listTheory.MAP_EQ_CONS] >>
 qabbrev_tac `dst_ops = <|iao_ofst := d; iao_size := SOME k; iao_max_size := SOME k|>` >>
 qabbrev_tac `src_ops = <|iao_ofst := p; iao_size := SOME k; iao_max_size := SOME k|>` >>
 `¬may_overlap (bp_segment_from_ops actx.ac_dfg actx.ac_bp dst_ops)
               (bp_segment_from_ops actx.ac_dfg actx.ac_bp src_ops)` by
   (qpat_x_assum `¬avail_self_conflict actx inst` mp_tac >>
    simp[avail_self_conflict_def, avail_loc_spaces_def, bp_get_read_location_def,
         bp_get_write_location_def, mem_read_ops_def, mem_write_ops_def,
         is_raw_fmp_opcode_def, read_effects_def, write_effects_def,
         Abbr `dst_ops`, Abbr `src_ops`]) >>
 `regions_disjoint (w2n dst,w2n sz) (w2n src,w2n sz)` by
   (irule cse_absolute_segments_disjoint >>
    qexistsl [`dst_ops`, `src_ops`, `actx.ac_bp`, `actx.ac_dfg`,
              `k`, `k`, `s`, `s`] >>
    simp[Abbr `dst_ops`, Abbr `src_ops`]) >>
 irule listTheory.LIST_EQ >> simp[read_memory_length, read_memory_read_byte] >>
 rpt strip_tac >> irule step_inst_base_OK_byte_frame >> qexists_tac `inst` >>
 simp[source_memory_write_ranges_def, sized_source_write_range_def] >>
 fs[regions_disjoint_def] >> decide_tac
QED
