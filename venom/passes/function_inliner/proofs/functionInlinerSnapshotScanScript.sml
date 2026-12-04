Theory functionInlinerSnapshotScan
Ancestors
  functionInlinerDefs functionInlinerOrigin functionInlinerFirstSplice o1FnScheduleDecompHelpers
  venomInst irSupply unitShapeDefs list option rtaSupplyProofs

Theorem fn_insts_mem_ir_id:
  MEM inst (fn_insts fn) ==> MEM inst.inst_id (fn_ir_inst_ids fn)
Proof
  simp[fn_insts_def, fn_ir_inst_ids_def, GSYM fn_insts_blocks_inst_ids, MEM_MAP] >>
  metis_tac[]
QED

Theorem inline_one_site_absent_id[local]:
  ~MEM id (fn_ir_inst_ids fn) ==> inline_one_site fn callee id ist = NONE
Proof
  Cases_on `inline_one_site fn callee id ist` >> simp[] >>
  PairCases_on `x` >> drule inline_one_site_selected_call >>
  metis_tac[fn_insts_mem_ir_id]
QED

Theorem inline_at_site_hit_list[local]:
  !fs fns ist'.
    ALL_DISTINCT (FLAT (MAP fn_ir_inst_ids fs)) /\ MEM caller fs /\
    MEM caller.fn_name reach /\ MEM site (fn_insts caller) /\
    site.inst_opcode = INVOKE /\ site.inst_operands = Label callee.fn_name::args /\
    inline_at_site reach callee site.inst_id fs ist = (fns,ist') ==>
    ?before after out. fs = before ++ caller::after /\
      fns = before ++ out::after /\
      inline_one_site caller callee site.inst_id ist = SOME (out,ist')
Proof
  Induct >> simp[ALL_DISTINCT_APPEND] >> rpt gen_tac >> strip_tac
  >- (gvs[] >> drule_all inline_one_site_present >>
      disch_then (qspec_then `ist` strip_assume_tac) >>
      gvs[inline_at_site_def] >> qexists_tac `[]` >> simp[]) >>
  `inline_one_site h callee site.inst_id ist = NONE` by
    (irule inline_one_site_absent_id >>
     `MEM site.inst_id (FLAT (MAP fn_ir_inst_ids fs))` by
       (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[fn_insts_mem_ir_id]) >>
     metis_tac[]) >>
  gvs[Once inline_at_site_def] >> pairarg_tac >> gvs[] >>
  qexistsl_tac [`h::before`, `after`] >> simp[]
QED

Theorem inline_at_site_snapshot_hit:
  ctx_inst_ids_distinct G /\ MEM caller G.ctx_functions /\
  MEM caller.fn_name reach /\ MEM site (fn_insts caller) /\
  site.inst_opcode = INVOKE /\ site.inst_operands = Label callee.fn_name::args /\
  inline_at_site reach callee site.inst_id G.ctx_functions ist = (fns,ist') ==>
  ?before after out. G.ctx_functions = before ++ caller::after /\
    fns = before ++ out::after /\
    inline_one_site caller callee site.inst_id ist = SOME (out,ist')
Proof
  pure_rewrite_tac[ctx_inst_ids_distinct_ir_ids] >> strip_tac >>
  drule_all_then ACCEPT_TAC inline_at_site_hit_list
QED
