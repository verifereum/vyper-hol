(*
 * Encoding well-formedness of generated assembly.
 *
 * TOP-LEVEL:
 *   codegen_assembly_asm_encoding_wf — codegen output of an OFFSET-free
 *     (unit_shape_ok) unit is asm_encoding_wf (codegen_assembly checks the
 *     program fits the 2-byte label pushes).
 *   codegen_assembly_push_ofst_source — each emitted offset references
 *     a source OFFSET with the same label and delta.
 *)

Theory codegenEncodingWf
Ancestors
  codegen asmWf asmTargetSafety symbolResolve planExec asmIR stackPlanGen
  stackPlanTypes stackPlanOps planEmissionProps contextPlanEmissionProps
  unitShapeDefs o2UnitShapeDefs o2UnitShapeProps venomInst list rich_list arithmetic finite_map words

(* ===== Encoded sizes ===== *)

Theorem encode_num_bytes_length_le_symbol_size:
  n < 65536 ==> LENGTH (encode_num_bytes n) <= symbol_size
Proof
  rw[Once encode_num_bytes_def, symbol_size_def] >>
  rw[Once encode_num_bytes_def] >>
  `n DIV 256 < 256` by simp[DIV_LT_X] >>
  `n DIV 256 DIV 256 = 0` by simp[DIV_EQ_0] >>
  simp[Once encode_num_bytes_def]
QED

Theorem compute_label_offsets_snoc:
  compute_label_offsets (SNOC inst prog) =
    (FST (compute_label_offsets prog) + asm_inst_size inst,
     case inst of
       AsmLabel lbl =>
         SND (compute_label_offsets prog) |+
           (lbl, FST (compute_label_offsets prog))
     | AsmDataHeader lbl =>
         SND (compute_label_offsets prog) |+
           (lbl, FST (compute_label_offsets prog))
     | _ => SND (compute_label_offsets prog))
Proof
  simp[compute_label_offsets_def, FOLDL_SNOC] >>
  Cases_on `FOLDL (λ(pc,labels) inst.
              (pc + asm_inst_size inst,
               case inst of
                 AsmLabel lbl => labels |+ (lbl,pc)
               | AsmDataHeader lbl => labels |+ (lbl,pc)
               | _ => labels)) (0,FEMPTY) prog` >>
  simp[]
QED

(* Every label offset is at most the total instruction size. *)
Theorem compute_label_offsets_bound:
  !prog.
    FST (compute_label_offsets prog) = SUM (MAP asm_inst_size prog) /\
    !lbl off. FLOOKUP (SND (compute_label_offsets prog)) lbl = SOME off ==>
              off <= SUM (MAP asm_inst_size prog)
Proof
  ho_match_mp_tac SNOC_INDUCT >>
  conj_tac >- simp[compute_label_offsets_def] >>
  rpt gen_tac >> strip_tac >>
  simp[compute_label_offsets_snoc, MAP_SNOC, SUM_SNOC] >>
  Cases_on `x` >> simp[FLOOKUP_UPDATE] >> rw[] >> res_tac >> simp[]
QED

(* ===== No SOPushOfst without OFFSET ===== *)

Theorem do_swap_no_push_ofst:
  do_swap dist ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  strip_tac >> drule do_swap_admin >> metis_tac[plan_admin_no_push_ofst]
QED

Theorem reorder_plan_no_push_ofst:
  reorder_plan dfg target_ops ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  strip_tac >> drule reorder_plan_admin >> metis_tac[plan_admin_no_push_ofst]
QED

Theorem emit_input_plan_no_push_ofst:
  !operands ps ops ps'.
  emit_input_plan opc operands live ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  rpt gen_tac >> strip_tac >> drule emit_input_plan_admin >>
  metis_tac[plan_admin_no_push_ofst]
QED

Theorem generate_emit_ops_no_push_ofst[local]:
  generate_emit_ops inst topics ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  strip_tac >> drule generate_emit_ops_origin >>
  rpt strip_tac >> first_x_assum (qspec_then `SOPushOfst lbl d` mp_tac) >>
  simp[plan_admin_op_def]
QED

Theorem generate_phi_plan_no_push_ofst[local]:
  generate_phi_plan inst live halting ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  metis_tac[generate_phi_plan_admin, plan_admin_no_push_ofst]
QED

Theorem generate_regular_inst_plan_no_push_ofst[local]:
  generate_regular_inst_plan liveness dfg cfg fn inst live halting term cur ps =
    (ops, ps') ==> !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  strip_tac >> rpt gen_tac >> drule generate_regular_inst_plan_preserves >>
  disch_then (qspec_then `\op. op <> SOPushOfst lbl d` mp_tac) >>
  impl_tac
  >- (conj_tac >- (Cases >> simp[plan_admin_op_def]) >>
      simp[EVERY_MEM] >> metis_tac[generate_emit_ops_no_push_ofst]) >>
  simp[EVERY_MEM]
QED

Theorem generate_inst_plan_no_push_ofst[local]:
  generate_inst_plan liveness dfg cfg fn inst live halting term cur ps =
    SOME (ops, ps') /\ inst.inst_opcode <> OFFSET ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  simp[generate_inst_plan_def] >> rpt IF_CASES_TAC >> simp[] >>
  metis_tac[generate_phi_plan_no_push_ofst,
            generate_regular_inst_plan_no_push_ofst]
QED

Theorem prepare_params_plan_no_push_ofst[local]:
  prepare_params_plan liveness fn ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  metis_tac[prepare_params_plan_admin, plan_admin_no_push_ofst]
QED

Theorem clean_stack_plan_no_push_ofst[local]:
  clean_stack_plan liveness cfg fn bb ps = (ops, ps') ==>
  !lbl d. ~MEM (SOPushOfst lbl d) ops
Proof
  metis_tac[clean_stack_plan_admin, plan_admin_no_push_ofst]
QED

Theorem data_segment_no_push_ofst[local]:
  !segs. ~MEM (AsmPushOfst lbl d) (data_segment_asm segs)
Proof
  Induct >> fs[data_segment_asm_def, data_section_asm_def, MEM_MAP] >>
  rpt gen_tac >> Cases_on `di` >> simp[]
QED

(* ===== Main theorem ===== *)

Theorem generate_inst_plan_push_ofst_source[local]:
  generate_inst_plan liveness dfg cfg fn inst live halting term cur ps = SOME (ops, ps') /\
  inst_shape_ok_at sh inst /\ MEM (SOPushOfst lbl d) ops ==>
  ?w. inst.inst_opcode = OFFSET /\ inst.inst_operands = [Lit w; Label lbl] /\ d = w2n w
Proof
  strip_tac >> Cases_on `inst.inst_opcode = OFFSET`
  >- (Cases_on `sh` >- fs[inst_shape_ok_def] >>
      `?w l. inst.inst_operands = [Lit w; Label l]` by
        (gvs[inst_shape_ok_at_def, o2_label_positions_ok_def] >>
         BasicProvers.EVERY_CASE_TAC >> fs[]) >>
      gvs[generate_inst_plan_def, generate_offset_plan_def, is_pre_codegen_opcode_def]) >>
  drule_all generate_inst_plan_no_push_ofst >>
  disch_then (qspecl_then [`lbl`, `d`] mp_tac) >> simp[]
QED

Triviality execute_plan_push_ofst_source:
  MEM (AsmPushOfst lbl d) (execute_plan fmp ops) ==> MEM (SOPushOfst lbl d) ops
Proof
  simp[execute_plan_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  rpt strip_tac >> rename1 `MEM (AsmPushOfst lbl d) (exec_stack_op fmp op)` >>
  Cases_on `op` >> gvs[exec_stack_op_def, MEM_REPLICATE] >>
  rename1 `SOPush opd` >> Cases_on `opd` >> gvs[exec_stack_op_def]
QED

Theorem codegen_assembly_push_ofst_source:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit /\
  MEM (AsmPushOfst lbl d) prog ==>
  ?fn inst w. MEM fn unit.cu_context.ctx_functions /\ MEM inst (fn_insts fn) /\
              inst.inst_opcode = OFFSET /\ inst.inst_operands = [Lit w; Label lbl] /\
              d = w2n w
Proof
  strip_tac >> CCONTR_TAC >>
  `?cp. generate_context_plan unit.cu_context = SOME cp /\
        prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
               data_segment_asm unit.cu_data_segment ++
               [AsmDataHeader "code_end"]` by
    (qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
     simp[codegen_assembly_def, AllCaseEqs()] >> rw[] >> simp[]) >>
  `EVERY (\fn. EVERY (\inst. inst_shape_ok_at sh inst /\
      ~(?w. inst.inst_opcode = OFFSET /\ inst.inst_operands = [Lit w; Label lbl] /\
            d = w2n w)) (fn_insts fn)) unit.cu_context.ctx_functions` by
    (Cases_on `sh` >>
     fs[unit_shape_ok_def, unit_shape_ok_at_def, fn_shape_ok_def,
        fn_shape_ok_at_components, EVERY_MEM] >> metis_tac[]) >>
  `EVERY (\op. op <> SOPushOfst lbl d) (context_plan_ops cp)` by
    (mp_tac (Q.INST [
       `Q` |-> `\inst. inst_shape_ok_at sh inst /\
          ~(?w. inst.inst_opcode = OFFSET /\ inst.inst_operands = [Lit w; Label lbl] /\
                d = w2n w)`,
       `P` |-> `\op. op <> SOPushOfst lbl d`,
       `ctx` |-> `unit.cu_context`, `cp` |-> `cp`] generate_context_plan_insts_preserves) >>
     simp[revert_postamble_def] >> impl_tac
     >- (rpt conj_tac >> rpt strip_tac >> simp[EVERY_MEM] >>
         metis_tac[generate_inst_plan_push_ofst_source,
                   prepare_params_plan_no_push_ofst, clean_stack_plan_no_push_ofst]) >> simp[]) >>
  `~MEM (SOPushOfst lbl d) (context_plan_ops cp)` by fs[EVERY_MEM] >>
  fs[MEM_APPEND, data_segment_no_push_ofst] >>
  metis_tac[execute_plan_push_ofst_source]
QED

Theorem codegen_assembly_no_push_ofst:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit ==>
  !lbl d. ~MEM (AsmPushOfst lbl d) prog
Proof
  strip_tac >> rpt strip_tac >>
  drule_all (SIMP_RULE std_ss [unit_shape_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] codegen_assembly_push_ofst_source)) >> strip_tac >>
  fs[unit_shape_ok_def, fn_shape_ok_def, inst_shape_ok_def, EVERY_MEM] >> metis_tac[]
QED

Theorem asm_symbols_ok_push_ofst:
  asm_symbols_ok prog /\ MEM (AsmPushOfst lbl d) prog ==>
  ?off. FLOOKUP (SND (compute_label_offsets prog)) lbl = SOME off /\ off + d < 65536
Proof
  strip_tac >>
  `EXISTS (\i. case i of AsmPushOfst _ _ => T | _ => F) prog` by
    (simp[EXISTS_MEM] >> qexists_tac `AsmPushOfst lbl d` >> simp[]) >>
  fs[asm_symbols_ok_def, asm_push_ofst_ok_def, EVERY_MEM] >>
  first_x_assum drule >>
  Cases_on `FLOOKUP (SND (compute_label_offsets prog)) lbl` >> simp[]
QED

Theorem codegen_assembly_asm_encoding_wf_at:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok_at sh unit ==>
  asm_encoding_wf prog
Proof
  strip_tac >>
  `?cp. generate_context_plan unit.cu_context = SOME cp /\
        assembly_target_safe rpolicy.rpol_target prog /\
        asm_symbols_ok prog /\
        prog = execute_plan cp.cp_initial_fmp (context_plan_ops cp) ++
               data_segment_asm unit.cu_data_segment ++
               [AsmDataHeader "code_end"]` by
    (qpat_x_assum `codegen_assembly _ _ = _` mp_tac >>
     simp[codegen_assembly_def, AllCaseEqs()] >> rw[] >> simp[]) >>
  qpat_x_assum `prog = _` kall_tac >>
  `EVERY (\inst. !name. inst = AsmOp name ==>
                        IS_SOME (evm_opcode_byte name)) prog /\
   EVERY (\inst. !bytes. inst = AsmPush bytes ==> LENGTH bytes <= 32) prog` by
    (gvs[assembly_target_safe_def, EVERY_MEM] >> rw[] >> res_tac >>
     gvs[asm_inst_target_safe_def, asm_opcode_target_supported_def] >>
     Cases_on `bytes = []` >> gvs[]) >>
  `SUM (MAP asm_inst_size prog) < 65536` by fs[asm_symbols_ok_def] >>
  qspec_then `prog` strip_assume_tac compute_label_offsets_bound >>
  Cases_on `compute_label_offsets prog` >> gvs[asm_encoding_wf_def] >>
  rpt conj_tac >> rpt strip_tac
  >- (fs[EVERY_EL] >> res_tac >> fs[])
  >- (irule encode_num_bytes_length_le_symbol_size >> res_tac >> simp[])
  >- (`MEM (AsmPushOfst lbl d) prog` by metis_tac[EL_MEM] >>
      drule_all asm_symbols_ok_push_ofst >> gvs[] >>
      MATCH_ACCEPT_TAC encode_num_bytes_length_le_symbol_size)
  >- (fs[EVERY_EL] >> res_tac >> fs[])
QED

Theorem codegen_assembly_asm_encoding_wf:
  codegen_assembly rpolicy unit = SOME prog /\ unit_shape_ok unit ==>
  asm_encoding_wf prog
Proof
  ACCEPT_TAC (SIMP_RULE std_ss [unit_shape_ok_at_o1]
    (Q.INST [`sh` |-> `ShapeO1`] codegen_assembly_asm_encoding_wf_at))
QED
