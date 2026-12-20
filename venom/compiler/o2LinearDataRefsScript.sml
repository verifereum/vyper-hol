Theory o2LinearDataRefs
Ancestors
  runtimeSymSrcData deploySymSrcData o1SymStaticData venomPipelineDriver
  venomCompilerWf list

Triviality data_bytes_refs_empty:
  (EVERY (\ds. EVERY (\di. case di of DataBytes _ => T | DataLabel _ => F)
                        ds.ds_items) unit.cu_data_segment <=>
   unit_data_label_refs unit = [])
Proof
  `!di. data_item_label_refs di = [] <=>
        case di of DataBytes _ => T | DataLabel _ => F` by
    (Cases >> simp[data_item_label_refs_def]) >>
  simp[unit_data_label_refs_def, data_section_label_refs_def,
       FLAT_EQ_NIL, EVERY_MAP, combinTheory.o_DEF]
QED

Theorem run_venom_pipeline_refs_empty:
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out /\
  unit_data_label_refs unit = [] ==> unit_data_label_refs out.po_unit = []
Proof
  strip_tac >>
  `out.po_unit.cu_data_segment = unit.cu_data_segment` by
    metis_tac[run_venom_pipeline_bytes_only, data_bytes_refs_empty] >>
  fs[unit_data_label_refs_def]
QED

Theorem linear_dispatch_final_data_refs_empty:
  rpolicy.rpol_frontend_dispatch = Linear /\
  (lower_vyper_runtime_unit tops rpolicy = SOME unit \/
   lower_vyper_deploy_unit tops rpolicy runtime_bc = SOME unit) /\
  run_venom_pipeline mem_ok calling_ok post_ok rpolicy spec unit = SOME out ==>
  unit_data_label_refs out.po_unit = []
Proof
  metis_tac[lower_vyper_runtime_unit_data_bytes, lower_vyper_deploy_unit_data_bytes,
            data_bytes_refs_empty, run_venom_pipeline_refs_empty]
QED
