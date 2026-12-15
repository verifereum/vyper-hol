Theory codegenSymO2Mode
Ancestors
  asmSymTable asmSplice asmSpliceOwn asmSymBridge codegenSymRel
  fnPlanPlaceRevertPostamble o2UnitShapeDefs symbolResolve finite_map

Definition sym_steps_mode_at_def:
  sym_steps_mode_at ShapeO1 allow_own p env own n ss =
    sym_steps_mode allow_own p env own n ss /\
  sym_steps_mode_at ShapeO2 allow_own p env own n ss =
    (if allow_own then sym_steps_own_tbl p env own n ss
     else sym_steps p env n ss)
End

Definition sym_table_lo_ok_def:
  sym_table_lo_ok lo p (env : string |-> byte list) <=>
    !h k l. MEM (h,k,l) (data_label_slots "" 0 (FILTER is_data_inst p)) /\
            h IN FDOM env ==>
      ?off. FLOOKUP lo l = SOME off /\ off < 2 ** (8 * symbol_size) /\
            TAKE symbol_size (DROP k (env ' h)) =
              pad_bytes symbol_size (encode_num_bytes off)
End

Definition asm_sym_rel_own_at_def:
  asm_sym_rel_own_at ShapeO1 lo p env own cs ss =
    asm_sym_rel_own lo p env own cs ss /\
  asm_sym_rel_own_at ShapeO2 lo p env own cs ss =
    (asm_sym_rel_own lo p env own cs ss /\ sym_table_lo_ok lo p env)
End

Definition code_labels_agree_at_def:
  code_labels_agree_at ShapeO1 prog lo = code_labels_agree prog lo /\
  code_labels_agree_at ShapeO2 prog lo =
    ((!l. MEM (AsmLabel l) prog ==> ?off. FLOOKUP lo l = SOME off /\
                                          off < dimword (:256)) /\
     (!l m. MEM (AsmLabel l) prog /\ MEM (AsmLabel m) prog /\
            lo ' l = lo ' m ==> l = m))
End

Definition offset_to_pc_with_def:
  offset_to_pc_with lo prog =
    FOLDL (\m (i, inst).
             case inst of
               AsmLabel l =>
                 (case FLOOKUP lo l of SOME off => m |+ (off, i) | NONE => m)
             | _ => m)
          (FEMPTY : (num, num) fmap) (MAPi (\i inst. (i, inst)) prog)
End

Definition pc_map_at_def:
  pc_map_at ShapeO1 prog lo = build_offset_to_pc prog /\
  pc_map_at ShapeO2 prog lo = offset_to_pc_with lo prog
End

Theorem sym_steps_mode_at_o1[simp]:
  sym_steps_mode_at ShapeO1 = sym_steps_mode
Proof
  simp[FUN_EQ_THM, sym_steps_mode_at_def]
QED

Theorem asm_sym_rel_own_at_o1[simp]:
  asm_sym_rel_own_at ShapeO1 = asm_sym_rel_own
Proof
  simp[FUN_EQ_THM, asm_sym_rel_own_at_def]
QED

Theorem code_labels_agree_at_o1[simp]:
  code_labels_agree_at ShapeO1 = code_labels_agree
Proof
  simp[FUN_EQ_THM, code_labels_agree_at_def]
QED

Theorem pc_map_at_o1[simp]:
  pc_map_at ShapeO1 prog lo = build_offset_to_pc prog
Proof
  simp[pc_map_at_def]
QED

Definition lo_reloc_o2_def:
  lo_reloc_o2 prog prog' =
    FUNION (SND (compute_label_offsets prog'))
      ((\off. off + 65536) o_f
         DRESTRICT (SND (compute_label_offsets prog))
                   {l | MEM (AsmLabel l) prog})
End

Definition lo_reloc_at_def:
  lo_reloc_at ShapeO1 prog prog' = lo_reloc prog prog' /\
  lo_reloc_at ShapeO2 prog prog' = lo_reloc_o2 prog prog'
End

Theorem lo_reloc_at_o1[simp]:
  lo_reloc_at ShapeO1 = lo_reloc
Proof
  simp[FUN_EQ_THM, lo_reloc_at_def]
QED
