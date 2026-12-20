Theory o2DataLabelRefs
Ancestors
  venomCompilerTypes venomCompilerWf venomInst venomFnScheduleRunnerProps
  unitLabelMap alist list pair rich_list

(* ===== Labels an instruction reads as values or jumps to by address ===== *)

(* PHI's value operands, paired with their source labels as resolve_phi
   reads them. *)
Definition phi_value_operands_def:
  phi_value_operands [] = [] /\
  phi_value_operands [_] = [] /\
  phi_value_operands (Label _ :: v :: rest) = v :: phi_value_operands rest /\
  phi_value_operands (_ :: _ :: rest) = phi_value_operands rest
End

(* The operands an instruction reads as values: not jump targets, PHI
   source labels or the INVOKE target. *)
Definition inst_value_operands_def:
  inst_value_operands inst =
    case (inst.inst_opcode, inst.inst_operands) of
      (JMP, _) => []
    | (PHI, ops) => phi_value_operands ops
    | (JNZ, c :: _) => [c]
    | (DJMP, sel :: _) => [sel]
    | (INVOKE, _ :: args) => args
    | (_, ops) => ops
End

(* l is a label some DJMP of C lists. *)
Definition ctx_djmp_listed_def:
  ctx_djmp_listed (C : venom_context) l <=>
    ?fn inst sel ops.
      MEM fn C.ctx_functions /\ MEM inst (fn_insts fn) /\
      inst.inst_opcode = DJMP /\ inst.inst_operands = sel :: ops /\
      MEM (Label l) ops
End

(* ===== Ownership: a static fact of the unit ===== *)

(* Section labels are distinct and apart from block labels; neither kind
   is the codegen's own "code_end" or "revert"; a label read as a value is a
   section label or "code_end", never a block label; every label a DJMP
   lists is a data item, so its jump table keeps its JUMPDEST through the
   assembly optimizer. *)
Definition unit_data_refs_ok_def:
  unit_data_refs_ok unit <=>
    ALL_DISTINCT (MAP (\ds. ds.ds_label) unit.cu_data_segment) /\
    ~MEM "code_end" (unit_label_namespace unit) /\
    ~MEM "revert" (unit_label_namespace unit) /\
    (!ds. MEM ds unit.cu_data_segment ==>
          ~MEM ds.ds_label (unit_label_namespace unit) /\
          ds.ds_label <> "code_end" /\ ds.ds_label <> "revert") /\
    (!l. ctx_djmp_listed unit.cu_context l ==>
         MEM l (unit_data_label_refs unit)) /\
    !fn inst l. MEM fn unit.cu_context.ctx_functions /\
                MEM inst (fn_insts fn) /\
                MEM (Label l) (inst_value_operands inst) ==>
      ~MEM l (unit_label_namespace unit) /\
      (l = "code_end" \/
       ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)
End

(* A label after the relabels, applied in order as
   apply_unit_data_relabels applies them to the data items. *)
Definition relabel_label_def:
  relabel_label rels l =
    FOLDL (\cur (old,new). if cur = old then new else cur) l rels
End

Theorem fold_data_relabels_section[local]:
  !rels ds.
    FOLDL (\section entry. map_unit_data_section [entry] section) ds rels =
    ds with ds_items := MAP
      (\item. case item of
         DataBytes bytes => DataBytes bytes
       | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items
Proof
  Induct
  >- (simp[relabel_label_def] >>
      `(\item. case item of DataBytes bytes => DataBytes bytes
                         | DataLabel l => DataLabel l) = I`
        by (simp[FUN_EQ_THM] >> Cases >> simp[]) >>
      simp[]) >>
  Cases_on `h` >>
  simp[map_unit_data_section_def, MAP_MAP_o, combinTheory.o_DEF,
       data_section_component_equality] >>
  gen_tac >> irule MAP_CONG >> simp[] >>
  Cases >> simp[map_unit_data_item_def, relabel_label_def, ALOOKUP_def] >>
  Cases_on `q = s` >> simp[]
QED

Theorem apply_unit_data_relabels_items:
  (apply_unit_data_relabels rels unit).cu_data_segment =
  MAP (\ds. ds with ds_items := MAP
        (\item. case item of
           DataBytes bytes => DataBytes bytes
         | DataLabel l => DataLabel (relabel_label rels l)) ds.ds_items)
      unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_segment, fold_data_relabels_section]
QED

Theorem apply_unit_data_relabels_refs:
  unit_data_label_refs (apply_unit_data_relabels rels unit) =
  MAP (relabel_label rels) (unit_data_label_refs unit)
Proof
  simp[unit_data_label_refs_def, apply_unit_data_relabels_items,
       MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> rpt strip_tac >>
  simp[data_section_label_refs_def, MAP_FLAT, MAP_MAP_o, combinTheory.o_DEF] >>
  AP_TERM_TAC >> irule MAP_CONG >> simp[] >> Cases >>
  simp[data_item_label_refs_def]
QED

Theorem apply_unit_data_relabels_headers:
  MAP (\ds. ds.ds_label) (apply_unit_data_relabels rels unit).cu_data_segment =
  MAP (\ds. ds.ds_label) unit.cu_data_segment
Proof
  simp[apply_unit_data_relabels_items, MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem relabel_label_append:
  relabel_label (xs ++ ys) = relabel_label ys o relabel_label xs
Proof
  simp[FUN_EQ_THM, relabel_label_def, FOLDL_APPEND]
QED

Theorem relabel_label_nil[simp]:
  relabel_label [] = I
Proof
  simp[FUN_EQ_THM, relabel_label_def]
QED

Theorem relabel_label_cons:
  !p ps. relabel_label (p::ps) = relabel_label ps o relabel_label [p]
Proof
  simp[FUN_EQ_THM, relabel_label_def, pairTheory.FORALL_PROD]
QED

Theorem relabel_label_avoids_sources:
  !rels l. ~MEM l (MAP FST rels) ==> relabel_label rels l = l
Proof
  Induct >> simp[] >> Cases_on `h` >> simp[] >> rpt strip_tac >>
  rename1 `relabel_label ((source,target)::rels) l = l` >>
  `relabel_label [(source,target)] l = l` by simp[relabel_label_def] >>
  simp[Once relabel_label_cons]
QED
