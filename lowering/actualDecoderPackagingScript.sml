(* Ownership in the entry function, before internal-function segments. *)
Theory actualDecoderPackaging
Ancestors
  loweringPackageInsts loweringShapeProps loweringShapeDefs loweringShapeRules unitShapeDefs fragExec abiDecoderCode
  vyperCompiler moduleLowering compileEnv venomInst venomExecProps
  venomPipelineDriver venomCompilerWf list rich_list

Theorem decoder_code_member_state_insts:
  abi_decoder_code_member inst st <=> MEM inst (state_insts st)
Proof
  simp[abi_decoder_code_member_def, state_insts_def, all_blocks_def,
       MEM_FLAT, MEM_MAP] >> metis_tac[]
QED

Theorem decoder_code_member_prefix:
  cs_extends decoder_end entry_end /\ abi_decoder_code_member inst decoder_end ==>
  MEM inst (state_insts entry_end)
Proof
  strip_tac >> drule state_insts_cs_extends >>
  gvs[decoder_code_member_state_insts]
QED

Theorem external_phase_packaged_entry:
  compile_internal_fn_bodies internal_fns entry_end = (r,final) /\
  shape_state entry_end /\ EVERY internal_fn_shape_ok internal_fns /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) /\
  EVERY (\d. ~compiler_label (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks entry_end)))
    (internal_fn_descriptors internal_fns) ==>
  ?functions. extract_context_with_internals "__entry" internal_fns final =
    SOME (mk_venom_context
      (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end)) :: functions)
      (SOME "__entry"), REVERSE final.cs_data_sections)
Proof
  strip_tac >> drule_all compile_internal_fn_bodies_shape >> strip_tac >>
  drule_all package_internal_blocks_segments >> strip_tac >>
  simp[extract_context_with_internals_def, GSYM all_blocks_def] >>
  metis_tac[]
QED

Theorem external_phase_decoder_owned:
  cs_extends decoder_end entry_end /\ abi_decoder_code_member inst decoder_end ==>
  MEM inst (fn_insts (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end))))
Proof
  strip_tac >> drule_all decoder_code_member_prefix >>
  simp[fn_insts_def, mk_raw_function_def, state_insts_def,
       MEM_fn_insts_blocks_iff, MEM_FLAT, MEM_MAP, order_abi_encode_blocks_mem] >> metis_tac[]
QED

Theorem external_phase_extracted_decoder_owned:
  compile_internal_fn_bodies internal_fns entry_end = (r,final) /\
  shape_state entry_end /\ EVERY internal_fn_shape_ok internal_fns /\
  EVERY (\d. internal_label_ok (FST d)) (internal_fn_descriptors internal_fns) /\
  ALL_DISTINCT (MAP FST (internal_fn_descriptors internal_fns)) /\
  EVERY (\d. ~compiler_label (FST d) /\
    ~MEM (FST d) (MAP (\bb. bb.bb_label) (all_blocks entry_end)))
    (internal_fn_descriptors internal_fns) /\
  extract_context_with_internals "__entry" internal_fns final = SOME (ctx,data) /\
  cs_extends decoder_end entry_end /\ abi_decoder_code_member inst decoder_end ==>
  MEM (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end))) ctx.ctx_functions /\
  MEM inst (fn_insts (mk_raw_function "__entry" (order_abi_encode_blocks (all_blocks entry_end))))
Proof
  strip_tac >> drule_all external_phase_packaged_entry >> strip_tac >>
  gvs[mk_venom_context_def] >> irule external_phase_decoder_owned >>
  goal_assum (drule_at Any) >> simp[]
QED

Theorem runtime_external_internal_phase_split:
  compile_generate_runtime selectors external_fns internal_fns fallback_fn
    Linear bucket_count fn_metadata_bytes dense_buckets entry_info first = ((),final) ==>
  ?entry_end r.
    compile_generate_runtime selectors external_fns [] fallback_fn
      Linear bucket_count fn_metadata_bytes dense_buckets entry_info first = ((),entry_end) /\
    compile_internal_fn_bodies internal_fns entry_end = (r,final)
Proof
  pure_rewrite_tac[Once loweringShapePropsTheory.compile_generate_runtime_linear_append_internals] >>
  simp[comp_bind_def, comp_ignore_bind_def, comp_return_def] >>
  rpt (pairarg_tac >> simp[]) >>
  strip_tac >> gvs[]
QED

Theorem external_runtime_phase_shape:
  EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\
  EVERY external_fn_shape_ok external_fns /\ fallback_shape_ok fallback_fn /\
  shape_state first /\
  compile_generate_runtime selectors external_fns [] fallback_fn
    Linear bucket_count fn_metadata_bytes dense_buckets entry_info first = ((),entry_end) ==>
  shape_state entry_end /\ cs_extends first entry_end /\
  shape_extends F jump_label_ok first entry_end
Proof
  strip_tac >>
  mp_tac (Q.SPECL [`selectors`, `external_fns`, `fallback_fn`, `bucket_count`,
      `fn_metadata_bytes`, `dense_buckets`, `entry_info`]
    (Q.INST [`VP` |-> `combin$K T`] compile_linear_runtime_entry_shape)) >>
  simp[shape_step_def] >> disch_then drule >> simp[shape_extends_def]
QED

Theorem runtime_external_boundary:
  compile_generate_runtime selectors external_fns internal_fns fallback_fn
    Linear bucket_count fn_metadata_bytes dense_buckets entry_info first = ((),final) /\
  EVERY (\(sel,lbl,z). isPREFIX "fn_" lbl) selectors /\
  EVERY external_fn_shape_ok external_fns /\ fallback_shape_ok fallback_fn /\
  shape_state first ==>
  ?entry_end r.
    compile_generate_runtime selectors external_fns [] fallback_fn
      Linear bucket_count fn_metadata_bytes dense_buckets entry_info first = ((),entry_end) /\
    compile_internal_fn_bodies internal_fns entry_end = (r,final) /\
    shape_state entry_end /\ cs_extends first entry_end /\
    shape_extends F jump_label_ok first entry_end
Proof
  strip_tac >> drule runtime_external_internal_phase_split >> strip_tac >>
  drule_all external_runtime_phase_shape >> strip_tac >>
  goal_assum (drule_at Any) >> goal_assum (drule_at Any) >> simp[]
QED

Theorem external_entry_fn_has_code:
  cs_extends first last /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks last)) ==>
  fn_has_code first last (mk_raw_function "__entry" (all_blocks last))
Proof
  strip_tac >> simp[fn_has_code_def, mk_raw_function_def] >> conj_tac
  >- (rpt strip_tac >> irule MEM_lookup_block >> simp[] >>
      fs[emitted_blocks_def, all_blocks_def] >>
      metis_tac[MEM_TAKE, MEM_REVERSE]) >>
  qexists_tac `<|bb_label := last.cs_current_bb; bb_instructions := last.cs_current_insts|>` >>
  simp[] >> irule MEM_lookup_block >> simp[all_blocks_def]
QED

Theorem external_decoder_fn_has_code:
  cs_extends first decoder_start /\ cs_extends decoder_start decoder_end /\
  cs_extends decoder_end entry_end /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks entry_end)) ==>
  fn_has_code decoder_start decoder_end (mk_raw_function "__entry" (all_blocks entry_end))
Proof
  strip_tac >> irule fn_has_code_mid >> simp[] >>
  qexistsl_tac [`entry_end`, `first`] >> simp[] >>
  irule external_entry_fn_has_code >> simp[] >>
  metis_tac[cs_extends_trans]
QED

Theorem checked_pipeline_input_wf:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out ==>
  unit_wf unit
Proof
  Cases_on `unit_wf unit` >> simp[run_venom_pipeline_def]
QED

Theorem distinct_flat_member[local]:
  !xss xs. ALL_DISTINCT (FLAT xss) /\ MEM xs xss ==> ALL_DISTINCT xs
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> metis_tac[]
QED

Theorem checked_pipeline_entry_labels:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out /\
  MEM (mk_raw_function "__entry" (all_blocks entry_end)) unit.cu_context.ctx_functions ==>
  ALL_DISTINCT (MAP (\bb. bb.bb_label) (all_blocks entry_end))
Proof
  strip_tac >> drule checked_pipeline_input_wf >>
  simp[unit_wf_def, unit_labels_wf_def, unit_label_namespace_def] >> strip_tac >>
  drule distinct_flat_member >>
  disch_then (qspec_then `fn_labels (mk_raw_function "__entry" (all_blocks entry_end))` mp_tac) >>
  impl_tac >- (simp[MEM_MAP] >> goal_assum (drule_at Any) >> simp[]) >>
  simp[fn_labels_def, mk_raw_function_def]
QED
