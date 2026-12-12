(*
 * Data sections and their labels at O2: where the jump tables and the
 * literal pool sit in a run's code, and how a pass that relabels data
 * relates its input run to its output run.  Draft: statements only.
 *
 * Every stage runs on the final code bytes; only the label map differs.
 *
 * TOP-LEVEL: unit_data_refs_ok, unit_data_layout, labels_relabeled,
 *   ctx_relabel_bisim, cfg_norm_stage_step, cfg_norm_djmp_split_correct
 *   (the split-DJMP edge theorem's statement).
 *)
Theory o2DataLayout
Ancestors
  cfgNormCorrectness unitLabelMap venomFnScheduleRunner symbolResolve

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

(* ===== Ownership and width: a static fact of the unit ===== *)

Definition data_section_size_def:
  data_section_size ds = SUM (MAP asm_inst_size (data_section_asm ds))
End

(* Section labels are distinct and apart from block labels; neither kind
   is the codegen's own "code_end" or "revert"; a label read as a value is a
   section label or "code_end", never a block label; every label a DJMP
   lists is a data item, so its jump table keeps its JUMPDEST through the
   assembly optimizer; an OFFSET's delta stays within its section, so the
   pushed address fits the symbol width (asm_symbols_ok bounds the whole
   program below 2^16). *)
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
    !fn inst. MEM fn unit.cu_context.ctx_functions /\
              MEM inst (fn_insts fn) ==>
      (!l. MEM (Label l) (inst_value_operands inst) ==>
           ~MEM l (unit_label_namespace unit) /\
           (l = "code_end" \/
            ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l)) /\
      (!d l. inst.inst_opcode = OFFSET /\
             inst.inst_operands = [Lit d; Label l] ==>
             ?ds. MEM ds unit.cu_data_segment /\ ds.ds_label = l /\
                  w2n d <= data_section_size ds)
End

(* ===== The layout of one unit in one state ===== *)

(* A section sits in the code at its label's address with the bytes
   codegen emits for it; each label item's target has an address that
   fits the symbol width. *)
Definition data_section_laid_out_def:
  data_section_laid_out (s : venom_state) ds <=>
    ?a. FLOOKUP s.vs_labels ds.ds_label = SOME a /\
        (!l. MEM (DataLabel l) ds.ds_items ==>
             ?b. FLOOKUP s.vs_labels l = SOME b /\
                 w2n b < 2 ** (8 * symbol_size)) /\
        let bs = FLAT (MAP (encode_inst (w2n o_f s.vs_labels))
                           (data_section_asm ds)) in
          w2n a + LENGTH bs <= LENGTH s.vs_code /\
          TAKE (LENGTH bs) (DROP (w2n a) s.vs_code) = bs
End

(* Every label a DJMP lists has an address no other label shares. *)
Definition djmp_targets_resolve_def:
  djmp_targets_resolve labels (C : venom_context) <=>
    !l. ctx_djmp_listed C l ==>
        ?a. FLOOKUP labels l = SOME a /\ resolve_label_addr labels a = SOME l
End

(* The semantics never writes vs_labels or vs_code, so an entry state's
   layout holds along its run and in every callee frame. *)
Definition unit_data_layout_def:
  unit_data_layout unit (s : venom_state) <=>
    EVERY (data_section_laid_out s) unit.cu_data_segment /\
    djmp_targets_resolve s.vs_labels unit.cu_context
End

(* ===== Two runs of a pass that relabels data ===== *)

(* A label after the relabels, applied in order as
   apply_unit_data_relabels applies them to the data items. *)
Definition relabel_label_def:
  relabel_label rels l =
    FOLDL (\cur (old,new). if cur = old then new else cur) l rels
End

(* s' is s with the label map of unit's output: the section labels and
   "code_end" keep their addresses, and each label a data item of unit
   names has, under its relabelled name, its old address, so the shared
   code bytes of every data item name it in both.  Other labels are
   unrelated: no run reads them. *)
Definition labels_relabeled_def:
  labels_relabeled unit rels (s : venom_state) s' <=>
    s' = s with vs_labels := s'.vs_labels /\
    FLOOKUP s'.vs_labels "code_end" = FLOOKUP s.vs_labels "code_end" /\
    (!ds. MEM ds unit.cu_data_segment ==>
          FLOOKUP s'.vs_labels ds.ds_label = FLOOKUP s.vs_labels ds.ds_label) /\
    (!l. MEM l (unit_data_label_refs unit) ==>
         FLOOKUP s'.vs_labels (relabel_label rels l) = FLOOKUP s.vs_labels l)
End

Definition result_with_labels_def:
  result_with_labels labels (OK s) = OK (s with vs_labels := labels) /\
  result_with_labels labels (Halt s) = Halt (s with vs_labels := labels) /\
  result_with_labels labels (Abort a s) =
    Abort a (s with vs_labels := labels) /\
  result_with_labels labels (IntRet v s) =
    IntRet v (s with vs_labels := labels) /\
  result_with_labels labels (Error e) = Error e
End

(* ctx_bisim with fuel map f forward, between unit's context run under
   one label map and C' run under the relabelled one, every DJMP target
   resolving in both: frames end alike up to the label map. *)
Definition ctx_relabel_bisim_def:
  ctx_relabel_bisim f unit rels C' <=>
    ctx_fn_names C' = ctx_fn_names unit.cu_context /\
    !name fn.
      lookup_function name unit.cu_context.ctx_functions = SOME fn ==>
      ?fn'. lookup_function name C'.ctx_functions = SOME fn' /\
            fn_entry_label fn' = fn_entry_label fn /\
            !s s'.
              fn_entry_state fn s /\ labels_relabeled unit rels s s' /\
              djmp_targets_resolve s.vs_labels unit.cu_context /\
              djmp_targets_resolve s'.vs_labels C' ==>
              (!fuel. terminates (run_blocks fuel unit.cu_context fn s) ==>
                 frame_result_rel (run_blocks fuel unit.cu_context fn s)
                   (result_with_labels s.vs_labels
                      (run_blocks (f fuel) C' fn' s'))) /\
              (!fuel'. terminates (run_blocks fuel' C' fn' s') ==>
                 ?fuel. frame_result_rel (run_blocks fuel unit.cu_context fn s)
                          (result_with_labels s.vs_labels
                             (run_blocks fuel' C' fn' s')))
End

(* ===== The split-DJMP edge theorem (statement only) ===== *)

(* One CFGNormalization stage across a unit, each function normalised with
   its own supply, as the runner's per-function schedule reaches it:
   relss holds each function's relabels; the output block labels are
   distinct across the unit. *)
Definition cfg_norm_stage_step_def:
  cfg_norm_stage_step unit relss ctx <=>
    ctx.ctx_entry = unit.cu_context.ctx_entry /\
    ctx.ctx_global_reserved = unit.cu_context.ctx_global_reserved /\
    LENGTH ctx.ctx_functions = LENGTH unit.cu_context.ctx_functions /\
    LENGTH relss = LENGTH unit.cu_context.ctx_functions /\
    (!i. i < LENGTH unit.cu_context.ctx_functions ==>
         ?s s'. ir_supply_covers_fn s (EL i unit.cu_context.ctx_functions) /\
                ir_supply_inst_ok s /\
                (!ds. MEM ds unit.cu_data_segment ==>
                      MEM ds.ds_label s.irs_used_labels) /\
                cfg_norm_function_supply s
                  (EL i unit.cu_context.ctx_functions) =
                SOME (EL i ctx.ctx_functions, EL i relss, s')) /\
    ALL_DISTINCT (FLAT (MAP fn_labels ctx.ctx_functions))
End

(* CFGNormalization's stage, DJMP edges included: the unit with its
   functions normalised and the relabels applied to its data segment is
   bisimilar to the original under the relabelled label map, within the
   stage's fuel map; every state laid out for the output has a relabelled
   state laid out for the input; and the unit facts the next stage needs
   hold of the output. *)
Definition cfg_norm_djmp_split_correct_def:
  cfg_norm_djmp_split_correct <=>
    !unit relss ctx.
      unit_labels_wf unit /\ unit_data_refs_ok unit /\
      EVERY wf_ssa unit.cu_context.ctx_functions /\
      EVERY fn_inst_wf unit.cu_context.ctx_functions /\
      EVERY wf_function unit.cu_context.ctx_functions /\
      EVERY first_block_no_preds unit.cu_context.ctx_functions /\
      cfg_norm_stage_step unit relss ctx ==>
      let rels = FLAT relss in
      let unit' = apply_unit_data_relabels rels
                    (unit with cu_context := ctx) in
        ctx_relabel_bisim (cfg_norm_fuel ctx) unit rels ctx /\
        (!vs'. unit_data_layout unit' vs' ==>
               ?vs. labels_relabeled unit rels vs vs' /\
                    unit_data_layout unit vs) /\
        EVERY wf_ssa ctx.ctx_functions /\
        EVERY wf_function ctx.ctx_functions /\
        unit_labels_wf unit' /\ unit_data_refs_ok unit'
End
