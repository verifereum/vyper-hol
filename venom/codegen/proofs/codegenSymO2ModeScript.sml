Theory codegenSymO2Mode
Ancestors
  asmSymTable asmSplice asmSpliceOwn asmSymBridge codegenSymRel
  fnPlanPlaceRevertPostamble o2UnitShapeDefs symbolResolve finite_map arithmetic

Definition sym_steps_mode_at_def:
  sym_steps_mode_at ShapeO1 allow_own p env own n ss =
    sym_steps_mode allow_own p env own n ss /\
  sym_steps_mode_at ShapeO2 allow_own p env own n ss =
    (if allow_own then sym_steps_own_tbl p env own n ss
     else sym_steps p env n ss)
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

Theorem sym_steps_mode_at_zero[simp]:
  sym_steps_mode_at sh allow_own p env own 0 ss = SymOK ss
Proof
  Cases_on `sh` >> Cases_on `allow_own` >>
  simp[sym_steps_mode_at_def, sym_steps_mode_def, sym_steps_def,
       sym_steps_own_def, sym_steps_own_tbl_def]
QED

Theorem sym_steps_mode_at_SUC:
  sym_steps_mode_at sh allow_own p env own (SUC n) ss =
    if ss.sym_base.as_pc >= LENGTH p then SymError "pc out of bounds"
    else case (if sh = ShapeO2 /\ allow_own then
                 sym_step_own_tbl p env own (EL ss.sym_base.as_pc p) ss
               else if allow_own then
                 sym_step_own p env own (EL ss.sym_base.as_pc p) ss
               else sym_step p env (EL ss.sym_base.as_pc p) ss) of
      SymOK mid => sym_steps_mode_at sh allow_own p env own n mid
    | r => r
Proof
  Cases_on `sh` >> Cases_on `allow_own` >>
  simp[sym_steps_mode_at_def, sym_steps_mode_def, sym_steps_def,
       sym_steps_own_def, sym_steps_own_tbl_def]
QED

Theorem sym_steps_mode_at_add:
  !m n ss. sym_steps_mode_at sh allow_own p env own (m + n) ss =
    case sym_steps_mode_at sh allow_own p env own m ss of
      SymOK mid => sym_steps_mode_at sh allow_own p env own n mid
    | r => r
Proof
  Cases_on `sh` >- simp[sym_steps_mode_add] >>
  Cases_on `allow_own` >>
  simp[sym_steps_mode_at_def, asmSpliceTheory.sym_steps_add] >>
  Induct >> simp[sym_steps_own_tbl_def, ADD_CLAUSES] >>
  rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  BasicProvers.CASE_TAC >> simp[]
QED

Theorem sym_steps_mode_at_compose:
  sym_steps_mode_at sh allow_own p env own m ss = SymOK mid /\
  sym_steps_mode_at sh allow_own p env own n mid = SymOK out ==>
  sym_steps_mode_at sh allow_own p env own (m + n) ss = SymOK out
Proof
  simp[sym_steps_mode_at_add]
QED

Theorem sym_steps_mode_at_single:
  asm_block_at p ss.sym_base.as_pc [inst] ==>
  sym_steps_mode_at sh allow_own p env own 1 ss =
    if sh = ShapeO2 /\ allow_own then sym_step_own_tbl p env own inst ss
    else if allow_own then sym_step_own p env own inst ss
    else sym_step p env inst ss
Proof
  strip_tac >>
  `ss.sym_base.as_pc < LENGTH p /\ EL ss.sym_base.as_pc p = inst` by
    fs[asmSemTheory.asm_block_at_def] >>
  Cases_on `sh` >> Cases_on `allow_own` >>
  rewrite_tac[ONE, sym_steps_mode_at_SUC] >> simp[] >>
  BasicProvers.CASE_TAC >> simp[]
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
