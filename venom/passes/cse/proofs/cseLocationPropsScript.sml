Theory cseLocationProps
Ancestors availExprDefs basePtrDefs memLocDefs venomMemDefs venomState venomEffects
  loadElimBPEmpty loadElimKeyReadOperational

Theorem cse_absolute_segment_fields:
 (!v. bp_get_ptrs bp v = []) /\
 eval_operand access.iao_ofst s = SOME offset /\
 access.iao_size = SOME size_op /\ eval_operand size_op s = SOME sz ==>
 (bp_segment_from_ops dfg bp access).ml_alloca = NONE /\
 (!n. (bp_segment_from_ops dfg bp access).ml_offset = SOME n ==> n = w2n offset) /\
 (!n. (bp_segment_from_ops dfg bp access).ml_size = SOME n ==> n = w2n sz)
Proof
 strip_tac >>
 `!op. bp_ptr_from_op bp op = NONE` by metis_tac[le_bp_empty_ptr_from_op] >>
 Cases_on `access.iao_ofst` >> Cases_on `size_op` >>
 gvs[bp_segment_from_ops_def, ml_undefined_def, eval_operand_def]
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

Theorem cse_absolute_slots_distinct:
 (!v. bp_get_ptrs ctx.ac_bp v = []) /\
 MEM (space,src.inst_opcode,inst.inst_opcode,eff)
   [(AddrSp_Storage,SLOAD,SSTORE,Eff_STORAGE);
    (AddrSp_Transient,TLOAD,TSTORE,Eff_TRANSIENT)] /\
 src.inst_operands = [read_op] /\ inst.inst_operands = [write_op;value] /\
 eval_operand read_op u = SOME x /\ eval_operand write_op s = SOME y /\
 ~avail_loc_conflict ctx inst src ==>
 x <> y
Proof
 strip_tac >>
 `MEM (eff,space) avail_loc_spaces /\ eff IN write_effects inst.inst_opcode /\
  addr_space_word_scale space = 1 /\
  MEM (src.inst_opcode,space)
    [(MLOAD,AddrSp_Memory); (SLOAD,AddrSp_Storage);
     (TLOAD,AddrSp_Transient); (CALLDATALOAD,AddrSp_Calldata)] /\
  MEM (inst.inst_opcode,space)
    [(MSTORE,AddrSp_Memory); (SSTORE,AddrSp_Storage); (TSTORE,AddrSp_Transient)]` by
   gvs[avail_loc_spaces_def, venomEffectsTheory.write_effects_def, addr_space_word_scale_def] >>
 drule_all le_configured_read_location >> strip_tac >>
 drule_all le_configured_write_location >> strip_tac >>
 `(bp_get_write_location ctx.ac_dfg ctx.ac_bp inst space).ml_size <> SOME 0` by
   simp[cse_absolute_slot_location_nonempty] >>
 drule_all cse_retained_location_nonoverlap >> strip_tac >>
 `regions_disjoint (w2n y,w2n (1w:bytes32)) (w2n x,w2n (1w:bytes32))` by
   (irule (Q.INST [`bp` |-> `ctx.ac_bp`, `dfg` |-> `ctx.ac_dfg`,
      `a` |-> `<|iao_ofst := write_op; iao_size := SOME (Lit 1w); iao_max_size := SOME (Lit 1w)|>`,
      `b` |-> `<|iao_ofst := read_op; iao_size := SOME (Lit 1w); iao_max_size := SOME (Lit 1w)|>`,
      `p` |-> `Lit 1w`, `q` |-> `Lit 1w`, `s` |-> `s`, `t` |-> `u`]
      cse_absolute_segments_disjoint) >>
    simp[eval_operand_def] >> metis_tac[]) >>
 strip_tac >> gvs[regions_disjoint_def]
QED
