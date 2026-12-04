Theory functionInlinerSiteReachMemoryStep
Ancestors
  functionInlinerSiteReachSync functionInlinerSiteStep
  frameRelocationCopyTaint frameRelocationTaintBounds lowerDloadMaskedStorage
  oracleExecProps venomInstProofs1 venomMemProps stepTaintVarFrame
  ptrDiscipline pred_set arithmetic list words finite_map
  venomState venomInst venomWf venomExecSemantics codegenRel
  functionInlinerSiteRun functionInlinerSiteGuard functionInlinerSiteRel o1LowerDloadOccurrence
  frameExecutionPrefix venomExecProofs unitTransformDefs
  functionInlinerSiteReplayAdvance frameJointTransition contextCodegenRel
  functionInlinerContract fnFrameRequestPrefix functionInlinerSiteReachOrdinaryPost

(* Drop the mask when talking about ghost inclusion: tainted bytes must
   themselves be paired, not just bytes on which the values agree. *)
Theorem inl_reach_mem_taint_demand:
  inl_reach_mem_taint lo sites dyn tn tt <=>
  demand_taint (inl_memory_demand sites dyn lo {}) tn.t_mem tt.t_mem
Proof
  simp[inl_reach_mem_taint_def, demand_taint_def, inl_memory_demand_def] >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Theorem inl_reach_write_lane[local]:
  (!a b a' b'. R a b /\ R a' b' ==> (a = a' <=> b = b')) /\
  (!k. k < len ==> R (d + k) (e + k)) /\ R a b ==>
  ((d <= a /\ a < d + len) <=> (e <= b /\ b < e + len)) /\
  (e <= b /\ b < e + len ==> a = d + (b - e))
Proof
  strip_tac >>
  `d <= a /\ a < d + len ==> b = e + (a - d)` by
    (strip_tac >> `a = d + (a - d) /\ a - d < len` by decide_tac >>
     metis_tac[]) >>
  `e <= b /\ b < e + len ==> a = d + (b - e)` by
    (strip_tac >> `b = e + (b - e) /\ b - e < len` by decide_tac >>
     metis_tac[]) >>
  decide_tac
QED

Theorem inl_reach_demand_write[local]:
  demand_taint R M N /\
  (!a b a' b'. R a b /\ R a' b' ==> (a = a' <=> b = b')) /\
  (!k. k < len ==> R (k + d) (k + e)) /\ V SUBSET U /\
  (!k. k IN V ==> k < len) ==>
  demand_taint R
    ((M DIFF {a | d <= a /\ a < len + d}) UNION IMAGE (\k. k + d) U)
    ((N DIFF {b | e <= b /\ b < len + e}) UNION IMAGE (\k. k + e) V)
Proof
  strip_tac >> simp[demand_taint_def, IN_IMAGE] >> rpt gen_tac >> strip_tac >>
  `!k. k < len ==> R (d+k) (e+k)` by metis_tac[ADD_COMM] >>
  drule_all inl_reach_write_lane >> strip_tac >>
  fs[demand_taint_def, SUBSET_DEF] >>
  gvs[] >> metis_tac[ADD_SUB2, ADD_COMM]
QED

Theorem inl_reach_demand_word[local]:
  demand_taint R M N /\ (!k. k < 32 ==> R (d + k) (e + k)) ==>
  mem_word_taint N e SUBSET mem_word_taint M d
Proof
  simp[demand_taint_def, mem_word_taint_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem inl_reach_key_taint_mono[local]:
  Y SUBSET X ==> key_taint Y key SUBSET key_taint X key
Proof
  simp[key_taint_def, SUBSET_DEF] >> metis_tac[]
QED

(* Local decoded operands and range facts. R is the unmasked byte pairing;
   a read's taint can be transported even when its byte value is masked. *)
Definition inl_reach_memory_inputs_def:
  inl_reach_memory_inputs R tn i s j t <=>
    j.inst_opcode = i.inst_opcode /\
    (case i.inst_opcode of
       MLOAD => ?p q v. i.inst_outputs = [v] /\
         eval_operands i.inst_operands s = SOME [p] /\
         eval_operands j.inst_operands t = SOME [q] /\
         (!k. k < 32 ==> R (w2n p + k) (w2n q + k))
     | MSTORE => ?p q a w a' w' x y. i.inst_outputs = [] /\
         i.inst_operands = [a;w] /\ j.inst_operands = [a';w'] /\
         eval_operand a s = SOME p /\ eval_operand a' t = SOME q /\
         eval_operand w s = SOME x /\ eval_operand w' t = SOME y /\
         word_agree_except (op_taint tn w) x y /\
         (!k. k < 32 ==> R (w2n p + k) (w2n q + k))
     | MCOPY => ?p q r u n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;r;n] /\
         eval_operands j.inst_operands t = SOME [q;u;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k)) /\
         (!k. k < w2n n ==> R (w2n r + k) (w2n u + k))
     | MSTORE8 => ?p q x. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;x] /\
         eval_operands j.inst_operands t = SOME [q;x] /\ R (w2n p) (w2n q)
     | CALLDATACOPY => ?p q r n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;r;n] /\
         eval_operands j.inst_operands t = SOME [q;r;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k))
     | CODECOPY => ?p q r n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;r;n] /\
         eval_operands j.inst_operands t = SOME [q;r;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k))
     | RETURNDATACOPY => ?p q r n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;r;n] /\
         eval_operands j.inst_operands t = SOME [q;r;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k))
     | DLOADBYTES => ?p q r n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [p;r;n] /\
         eval_operands j.inst_operands t = SOME [q;r;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k))
     | EXTCODECOPY => ?a p q r n. i.inst_outputs = [] /\
         eval_operands i.inst_operands s = SOME [a;p;r;n] /\
         eval_operands j.inst_operands t = SOME [a;q;r;n] /\
         (!k. k < w2n n ==> R (w2n p + k) (w2n q + k))
     | SHA3 => ?p q n v. i.inst_outputs = [v] /\
         eval_operands i.inst_operands s = SOME [p;n] /\
         eval_operands j.inst_operands t = SOME [q;n] /\
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t
     | LOG => ?tc ops ops' topics p q n. i.inst_outputs = [] /\
         i.inst_operands = Lit tc :: ops /\ j.inst_operands = Lit tc :: ops' /\
         LENGTH topics = w2n tc /\
         eval_operands ops s = SOME (topics ++ [n;p]) /\
         eval_operands ops' t = SOME (topics ++ [n;q]) /\
         read_memory (w2n p) (w2n n) s = read_memory (w2n q) (w2n n) t
     | SLOAD => ?key v. i.inst_outputs = [v] /\
         eval_operands i.inst_operands s = SOME [key] /\
         eval_operands j.inst_operands t = SOME [key]
     | TLOAD => ?key v. i.inst_outputs = [v] /\
         eval_operands i.inst_operands s = SOME [key] /\
         eval_operands j.inst_operands t = SOME [key]
     | ILOAD => ?key v. i.inst_outputs = [v] /\
         eval_operands i.inst_operands s = SOME [key] /\
         eval_operands j.inst_operands t = SOME [key] /\
         (!k. k < 32 ==> R (w2n key + k) (w2n key + k))
     | SSTORE => ?a w key x y. i.inst_outputs = [] /\
         i.inst_operands = [a;w] /\
         eval_operands i.inst_operands s = SOME [key;x] /\
         eval_operands j.inst_operands t = SOME [key;y] /\
         word_agree_except (op_taint tn w) x y
     | TSTORE => ?a w key x y. i.inst_outputs = [] /\
         i.inst_operands = [a;w] /\
         eval_operands i.inst_operands s = SOME [key;x] /\
         eval_operands j.inst_operands t = SOME [key;y] /\
         word_agree_except (op_taint tn w) x y
     | ISTORE => ?a w key x y. i.inst_outputs = [] /\
         i.inst_operands = [a;w] /\
         eval_operands i.inst_operands s = SOME [key;x] /\
         eval_operands j.inst_operands t = SOME [key;y] /\
         word_agree_except (op_taint tn w) x y /\
         (!k. k < 32 ==> R (w2n key + k) (w2n key + k))
     | _ => F)
End

Theorem inl_reach_memory_family[local]:
  inl_reach_memory_inputs R tn i s j t ==>
  MEM i.inst_opcode [MLOAD;MSTORE;MCOPY;MSTORE8;CALLDATACOPY;CODECOPY;
    RETURNDATACOPY;DLOADBYTES;EXTCODECOPY;SHA3;LOG;SLOAD;TLOAD;ILOAD;
    SSTORE;TSTORE;ISTORE]
Proof
  Cases_on `i.inst_opcode` >> simp[inl_reach_memory_inputs_def]
QED

Theorem inl_reach_memory_opcodes[local]:
  inl_reach_memory_inputs R tn i s j t ==>
  j.inst_opcode = i.inst_opcode /\
  ~is_terminator i.inst_opcode /\ ~is_alloca_op i.inst_opcode /\
  ~is_ext_call_op i.inst_opcode /\
  ~MEM i.inst_opcode [ALLOCA;DALLOCA;SETFMP;INVOKE;PHI;PARAM;ADD;SUB;ASSIGN;
                      CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]
Proof
  Cases_on `i.inst_opcode` >> simp[inl_reach_memory_inputs_def, is_terminator_def,
    is_alloca_op_def, is_ext_call_op_def]
QED

Theorem inl_reach_eval_operands[local]:
  !ops ws. eval_operands ops s = SOME ws <=>
           LIST_REL (\op w. eval_operand op s = SOME w) ops ws
Proof
  Induct >> Cases_on `ws` >> simp[eval_operands_def, AllCaseEqs()]
QED

Theorem inl_reach_empty_fresh[local]:
  inl_reach_memory_inputs R tn i s j t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  new_site_bytes s sp = {} /\ new_site_bytes t tp = {}
Proof
  strip_tac >> drule inl_reach_memory_opcodes >> strip_tac >>
  conj_tac >> irule frameRelocationMemoryTheory.new_site_bytes_unchanged >>
  gvs[] >>
  metis_tac[step_inst_base_preserves_allocas, step_inst_base_preserves_fmp_ordinary]
QED

Theorem inl_reach_memory_masked_demand[local]:
  inl_memory_demand sites dyn lo {} a b /\ a NOTIN M ==>
  inl_memory_demand sites dyn lo M a b
Proof
  simp[inl_memory_demand_def]
QED

Theorem inl_reach_memory_write_result[local]:
  i.inst_outputs = [] /\ f.if_tvar = tn.t_var /\ step_inst_base i f.if_state = OK sp /\
  step_inst_base j t = OK tp /\
  inl_R lo D (step_taint i f.if_state sp tn) sites dyn ids
    ((f with if_state := sp)::fs) tp ==>
  inl_effect_result lo D tn sites dyn ids f fs HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  strip_tac >>
  `f with <|if_state := sp; if_occ := f.if_occ; if_prov := f.if_prov;
            if_tvar := tn.t_var|> = f with if_state := sp` by
    simp[inl_frame_component_equality] >>
  `(step_taint i f.if_state sp tn).t_var = tn.t_var` by
    simp[step_taint_def, set_var_taint_def, DRESTRICT_UNIV] >>
  simp[inl_effect_result_def, occurrence_step_def, step_prov_def,
       set_prov_def, DRESTRICT_UNIV]
QED

Theorem inl_reach_memory_effect[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i f.if_state j t /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
    inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')) ==>
  inl_effect_result lo D tn sites dyn ids f fs HP PG i
    (step_inst_base i f.if_state) (step_inst_base j t)
Proof
  strip_tac >> drule inl_reach_memory_family >>
  simp_tac (srw_ss()) [MEM] >> strip_tac >>
  qpat_x_assum `inl_reach_memory_inputs _ _ _ _ _ _` mp_tac >>
  simp[inl_reach_memory_inputs_def] >>
  rpt strip_tac >>
  TRY (irule inl_storage_step >> simp[] >> metis_tac[] >> NO_TAC) >>
  TRY (irule inl_immutable_step >> simp[] >> metis_tac[] >> NO_TAC) >>
  TRY (irule inl_memory_observation_step >> simp[] >> metis_tac[] >> NO_TAC) >>
  TRY (irule inl_clean_write_step >> simp[] >> metis_tac[] >> NO_TAC) >>
  gvs[inl_reach_eval_operands, LIST_REL_CONS2]
  >- (fs[inl_effect_outputs_def] >>
      `!k. k < 32 /\ w2n p + k NOTIN tn.t_mem ==>
           inl_memory_demand sites dyn lo tn.t_mem (w2n p + k) (w2n q + k)` by
        (rpt strip_tac >> irule inl_reach_memory_masked_demand >> simp[]) >>
      drule_all inl_mload_step >>
      disch_then (qspecl_then [`PG`,`HP`] strip_assume_tac) >>
      fs[inl_effect_result_def])
  >- (`!k. k < 32 ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by simp[] >>
      drule_all inl_mstore_step >> strip_tac >>
      irule inl_reach_memory_write_result >> metis_tac[]) >>
  rename1 `!k. k < w2n n ==> inl_memory_demand sites dyn lo {} (k + w2n r) (k + w2n u)` >>
  `!k. k < w2n n /\ w2n r + k NOTIN tn.t_mem ==>
       inl_memory_demand sites dyn lo tn.t_mem (w2n r + k) (w2n u + k)` by
    (rpt strip_tac >> irule inl_reach_memory_masked_demand >> simp[]) >>
  `!k. k < w2n n ==> inl_memory_demand sites dyn lo {} (w2n p+k) (w2n q+k)` by simp[] >>
  drule_all inl_mcopy_step >> strip_tac >>
  irule inl_reach_memory_write_result >> metis_tac[]
QED

Theorem inl_reach_memory_base_ok[local]:
  inl_effect_result lo D tn sites dyn ids f fs HP PG i
    (step_inst_base i f.if_state) (OK tp) ==>
  ?sp. step_inst_base i f.if_state = OK sp /\
      inl_R lo D (step_taint i f.if_state sp tn) sites dyn ids
        ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
           if_prov := step_prov PG f.if_prov i sp;
           if_tvar := (step_taint i f.if_state sp tn).t_var|>)::fs) tp
Proof
  Cases_on `step_inst_base i f.if_state` >> simp[inl_effect_result_def]
QED

Theorem inl_reach_demand_clean_write[local]:
  demand_taint R M N /\
  (!a b a' b'. R a b /\ R a' b' ==> (a = a' <=> b = b')) /\
  (!k. k < len ==> R (k+d) (k+e)) ==>
  demand_taint R (M DIFF {a | d <= a /\ a < len+d})
                 (N DIFF {b | e <= b /\ b < len+e})
Proof
  mp_tac (Q.INST [`U` |-> `{}`, `V` |-> `{}`]
           (SPEC_ALL inl_reach_demand_write)) >> simp[]
QED

Theorem inl_reach_written_image[local]:
  {k+d | k IN U} = IMAGE (\k. k+d) U /\
  {k+d | k < len /\ k+r IN M} = IMAGE (\k. k+d) {k | k < len /\ k+r IN M}
Proof
  simp[EXTENSION, IN_IMAGE] >> metis_tac[]
QED

Theorem inl_reach_written_log[local]:
  i.inst_opcode = LOG ==> written_taint tn i s = {}
Proof
  strip_tac >> Cases_on `i.inst_operands` >> simp[written_taint_def] >>
  Cases_on `t` >> simp[] >> Cases_on `t'` >> simp[] >> Cases_on `t` >> simp[]
QED

Theorem inl_reach_memory_taint_mem[local]:
  inl_reach_memory_inputs R tn i s j t /\
  (!a b a' b'. R a b /\ R a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint tt b SUBSET op_taint tn a) i.inst_operands j.inst_operands /\
  taint_var_bounded tt.t_var /\
  demand_taint R tn.t_mem tt.t_mem /\
  new_site_bytes s sp = {} /\ new_site_bytes t tp = {} ==>
  demand_taint R (step_taint i s sp tn).t_mem (step_taint j t tp tt).t_mem
Proof
  strip_tac >> drule inl_reach_memory_family >>
  simp_tac (srw_ss()) [MEM] >> strip_tac >>
  gvs[inl_reach_memory_inputs_def, inl_reach_eval_operands, LIST_REL_CONS2] >>
  simp[step_taint_def, mem_taint_def, step_writes_def, inl_reach_written_log,
       written_taint_def, source_memory_write_ranges_def, fixed_source_write_range_def,
       sized_source_write_range_def, range_bytes_def] >>
  TRY (irule inl_reach_demand_clean_write >> simp[] >> NO_TAC) >>
  TRY (rename1 `i.inst_opcode = MSTORE8` >>
       pure_rewrite_tac[DECIDE ``!d:num. d+1 = 1+d``] >>
       irule inl_reach_demand_clean_write >>
       simp[DECIDE ``!n:num. n < 1 <=> n = 0``] >> NO_TAC) >>
  TRY (rename1 `i.inst_opcode = LOG` >>
       Cases_on `ops` >> Cases_on `ops'` >>
       gvs[written_taint_def] >> NO_TAC) >>
  pure_rewrite_tac[inl_reach_written_image, DECIDE ``!d:num. d+32 = 32+d``] >>
  irule inl_reach_demand_write >> simp[SUBSET_DEF] >>
  TRY (drule taint_var_bounded_operand >> simp[SUBSET_DEF] >> metis_tac[] >> NO_TAC) >>
  fs[demand_taint_def] >> metis_tac[]
QED

Theorem inl_reach_memory_taint_shared[local]:
  inl_reach_memory_inputs R tn i s j t /\
  LIST_REL (\a b. op_taint tt b SUBSET op_taint tn a) i.inst_operands j.inst_operands /\
  inl_reach_shared_taint tn tt ==>
  inl_reach_shared_taint (step_taint i s sp tn) (step_taint j t tp tt)
Proof
  strip_tac >> drule inl_reach_memory_family >>
  simp_tac (srw_ss()) [MEM] >> strip_tac >>
  gvs[inl_reach_memory_inputs_def, inl_reach_eval_operands, LIST_REL_CONS2,
      inl_reach_shared_taint_def] >>
  simp[step_taint_def, store_taint_def, adopt_reset_def, imm_taint_def] >>
  irule ld_key_update_mono >> simp[]
QED

Theorem inl_reach_memory_taint_out[local]:
  inl_reach_memory_inputs R tn i s j t /\
  inl_reach_shared_taint tn tt /\ demand_taint R tn.t_mem tt.t_mem ==>
  out_taint tt j t SUBSET out_taint tn i s
Proof
  strip_tac >> drule inl_reach_memory_family >>
  simp_tac (srw_ss()) [MEM] >> strip_tac >>
  gvs[inl_reach_memory_inputs_def, inl_reach_eval_operands, LIST_REL_CONS2,
      inl_reach_shared_taint_def] >>
  simp[out_taint_def] >>
  FIRST [irule inl_reach_demand_word >> qexists_tac `R` >> simp[],
         irule inl_reach_key_taint_mono >> simp[],
         Cases_on `ops` >> Cases_on `ops'` >>
         gvs[LIST_REL_NIL, LIST_REL_CONS2] >>
         rpt (CASE_TAC >> gvs[eval_operand_def])]
QED

Theorem inl_reach_noptr_prov[local]:
  inl_reach_memory_inputs R tn i s j t ==>
  out_prov PG G i sp = NONE /\ occurrence_out owner HP H i sp = NONE /\
  out_prov tPG tG j tp = NONE
Proof
  disch_then (strip_assume_tac o MATCH_MP inl_reach_memory_opcodes) >>
  fs[out_prov_def, occurrence_out_def]
QED

Theorem inl_reach_set_prov_none[local]:
  set_prov G outs NONE = DRESTRICT G (COMPL (set outs))
Proof
  Cases_on `outs` >> simp[set_prov_def]
QED

Theorem inl_reach_noptr_frame_ghost[local]:
  inl_effect_outputs f fs i j /\ f.if_tvar = tn.t_var /\ LENGTH i.inst_outputs <= 1 /\
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) (f::fs) /\
  FDOM sp.vs_vars SUBSET FDOM f.if_state.vs_vars UNION set i.inst_outputs /\
  out_prov PG f.if_prov i sp = NONE /\
  occurrence_out f.if_owner HP f.if_occ i sp = NONE /\
  out_prov tPG tG j tp = NONE /\
  out_taint tt j t SUBSET out_taint tn i f.if_state ==>
  EVERY (\g. inl_reach_frame_ghost sites dyn g (step_prov tPG tG j tp)
                (step_taint j t tp tt).t_var)
    ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
       if_prov := step_prov PG f.if_prov i sp;
       if_tvar := (step_taint i f.if_state sp tn).t_var|>)::fs)
Proof
  simp[inl_effect_outputs_def, inl_reach_frame_ghost_def, op_taint_def] >>
  strip_tac >> conj_tac
  >- (gen_tac >> strip_tac >> Cases_on `MEM v i.inst_outputs`
      >- (`MEM (f.if_var v) j.inst_outputs` by (simp[MEM_MAP] >> metis_tac[]) >>
          simp[step_prov_def, occurrence_step_def, set_prov_def, FLOOKUP_DRESTRICT,
               inl_reach_prov_def, step_taint_def] >>
          Cases_on `i.inst_outputs` >> fs[] >> Cases_on `t'` >>
          gvs[set_var_taint_def, FLOOKUP_UPDATE, FLOOKUP_DRESTRICT]) >>
      `v IN FDOM f.if_state.vs_vars /\ ~MEM (f.if_var v) j.inst_outputs` by
        (fs[SUBSET_DEF, MEM_MAP, INJ_DEF] >> metis_tac[]) >>
      fs[step_prov_def, occurrence_step_def, inl_reach_set_prov_none, FLOOKUP_DRESTRICT,
         step_taint_other_var] >> gvs[]) >>
  fs[EVERY_MEM, inl_reach_frame_ghost_def, op_taint_def] >> rpt strip_tac >>
  `~MEM (g.if_var v) j.inst_outputs` by (fs[MEM_MAP] >> metis_tac[]) >>
  gvs[step_prov_def, inl_reach_set_prov_none, FLOOKUP_DRESTRICT, step_taint_other_var] >>
  metis_tac[]
QED

Theorem inl_reach_memory_output_count[local]:
  inl_reach_memory_inputs R tn i s j t ==> LENGTH i.inst_outputs <= 1
Proof
  disch_then (fn th => assume_tac th >> mp_tac (MATCH_MP inl_reach_memory_family th)) >>
  simp[MEM] >> strip_tac >> gvs[inl_reach_memory_inputs_def]
QED

Theorem inl_reach_memory_fixed_fields[local]:
  inl_reach_memory_inputs R tn i s j t /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp ==>
  sp.vs_labels = s.vs_labels /\ tp.vs_labels = t.vs_labels /\
  sp.vs_params = s.vs_params /\ tp.vs_params = t.vs_params /\
  sp.vs_fmp = s.vs_fmp /\ tp.vs_fmp = t.vs_fmp /\
  sp.vs_allocas = s.vs_allocas /\ tp.vs_allocas = t.vs_allocas /\
  sp.vs_inst_idx = s.vs_inst_idx /\ tp.vs_inst_idx = t.vs_inst_idx
Proof
  strip_tac >> drule inl_reach_memory_opcodes >> strip_tac >>
  `~is_terminator j.inst_opcode` by simp[] >>
  imp_res_tac step_inst_base_preserves_all >>
  imp_res_tac step_inst_base_preserves_inst_idx >>
  fs[] >>
  rpt conj_tac >> irule step_inst_base_preserves_allocas >> simp[] >> metis_tac[]
QED

Theorem inl_reach_memory_available[local]:
  f.if_state = s /\
  inl_reach_memory_inputs R tn i s j t /\
  inl_effect_outputs f fs i j /\ inst_wf i /\ inst_wf j /\
  step_inst_base i s = OK sp /\ step_inst_base j t = OK tp /\
  EVERY (\g. inl_available g.if_var g.if_state t) (f::fs) ==>
  inl_available f.if_var sp tp /\ EVERY (\g. inl_available g.if_var g.if_state tp) fs
Proof
  strip_tac >> drule_all_then strip_assume_tac inl_reach_memory_fixed_fields >>
  drule inl_reach_memory_opcodes >> strip_tac >> fs[] >>
  `j.inst_opcode <> PHI /\ ~is_terminator j.inst_opcode` by simp[] >>
  imp_res_tac step_inst_base_fdom >>
  `!m:(string, bytes32) fmap. !k. IS_SOME (FLOOKUP m k) <=> k IN FDOM m` by
    (rpt gen_tac >> simp[FLOOKUP_DEF] >> IF_CASES_TAC >> simp[]) >>
  fs[inl_effect_outputs_def, inl_available_def, lookup_var_def, EVERY_MEM] >>
  rpt strip_tac >> gvs[] >> metis_tac[MEM_MAP]
QED

Theorem inl_reach_memory_occurrence_next[local]:
  inl_reach_memory_inputs R tn i s j t /\
  occurrence_annotation_ok fl n owner U B HP H stk PG G s /\
  sp.vs_allocas = s.vs_allocas ==>
  occurrence_annotation_ok fl n owner U B HP (occurrence_step owner HP H i sp)
    stk PG (step_prov PG G i sp) (sp with vs_inst_idx := k)
Proof
  strip_tac >> drule inl_reach_memory_opcodes >>
  simp[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >> strip_tac >>
  fs[occurrence_annotation_ok_def, occurrence_allocas_ok_def] >>
  irule occurrence_step_nonalloca_erasure >> simp[]
QED

Theorem inl_reach_memory_source_fetch[local]:
  wf_function fn /\ active_inst fn i s /\
  inl_reach_memory_inputs R tn i s j t /\
  step_inst k C i s = OK sp ==>
  ?ni. active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) /\ ni.inst_opcode <> PHI
Proof
  strip_tac >> drule inl_reach_memory_opcodes >> strip_tac >> fs[] >>
  drule_all active_inst_next_nonterminator >> strip_tac >>
  qexists_tac `inst'` >> simp[] >> strip_tac >>
  `sp.vs_current_bb = s.vs_current_bb` by
    (qpat_x_assum `step_inst k C i s = _` mp_tac >> simp[step_inst_non_invoke] >>
     strip_tac >> drule_all step_inst_base_preserves_all >> simp[]) >>
  `ALL_DISTINCT (fn_labels fn)` by fs[wf_function_def] >>
  imp_res_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup >>
  gvs[get_instruction_def, AllCaseEqs()] >>
  `bb_well_formed bb` by (fs[wf_function_def, EVERY_MEM] >> metis_tac[lookup_block_MEM]) >>
  `s.vs_inst_idx < LENGTH bb.bb_instructions` by decide_tac >>
  drule_all phi_before_non_phi >> simp[]
QED

Theorem inl_reach_memory_boundary_advance[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s [] FEMPTY [] []) n owner U B HP H f fs a susp sites dyn /\
  occ_frame_reachable vs C stk PG G' tn' fn i' s' n owner U B HP H' /\
  f' = f with <|if_state := s'; if_prov := G'; if_occ := H'; if_tvar := tn'.t_var|> /\
  inl_at_activation vs C' a' /\ inl_site_frame_position site f' fs a' /\
  inl_R lo D tn' sites dyn (inl_site_clone_ids site) (f'::fs) a'.ia_state /\
  EVERY (\g. inl_available g.if_var g.if_state a'.ia_state) (f'::fs) /\
  a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
  a'.ia_state.vs_params = a.ia_state.vs_params /\ s'.vs_params = s.vs_params /\
  a'.ia_state.vs_fmp = a.ia_state.vs_fmp /\ s'.vs_fmp = s.vs_fmp ==>
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G' tn' fn i' s' [] FEMPTY [] []) n owner U B HP H' f' fs a' susp sites dyn
Proof
  simp[inl_site_boundary_def] >> strip_tac >>
  `inl_dynamic_geometry (dyn_floor C vs) dyn s' a'.ia_state` by
    (qpat_x_assum `inl_dynamic_geometry _ _ _ _` mp_tac >>
     asm_rewrite_tac[inl_dynamic_geometry_def]) >>
  fs[] >> Cases_on `fs` >> fs[]
  >- (irule inl_saved_activations_advance >> simp[] >> metis_tac[SUBMAP_REFL]) >>
  Cases_on `t` >> fs[] >>
  irule inl_saved_activations_advance >> simp[] >> metis_tac[SUBMAP_REFL]
QED

Theorem inl_reach_memory_activation_advance[local]:
  inl_site_boundary vs C C' lo D site
    (JointConfig stk PG G tn fn i s [] FEMPTY [] []) n owner U B HP H f fs a susp sites dyn /\
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  active_inst fn i s /\ active_inst fn ni (sp with vs_inst_idx := SUC s.vs_inst_idx) /\
  ni.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\ ~is_terminator i.inst_opcode /\
  ~is_terminator a.ia_inst.inst_opcode /\
  step_inst k C i s = OK sp /\ step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
  ALL_DISTINCT (fn_labels a.ia_fn) /\
  active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx) ==>
  ?a'. inl_at_activation vs C' a' /\ a'.ia_fn = a.ia_fn /\ a'.ia_entry = a.ia_entry /\
       a'.ia_state = tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx /\
       a'.ia_inst = nj /\ inl_site_frame_position site
         (f with if_state := sp with vs_inst_idx := SUC s.vs_inst_idx) fs a'
Proof
  strip_tac >> fs[inl_site_boundary_def] >>
  `active_inst f.if_fn i f.if_state /\ step_inst k C i f.if_state = OK sp /\
   active_inst f.if_fn ni (sp with vs_inst_idx := SUC f.if_state.vs_inst_idx)` by simp[] >>
  drule_all inl_site_replay_next_activation >> strip_tac >>
  qexists_tac `b` >> simp[] >>
  `active_inst b.ia_fn b.ia_inst b.ia_state` by
    (fs[inl_at_activation_def] >> irule execution_prefix_active >> metis_tac[]) >>
  metis_tac[lowerDloadPtrRawReachableTheory.active_inst_block_lookup, optionTheory.SOME_11]
QED

Theorem inl_reach_memory_step_ghosts[local]:
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i f.if_state j t /\
  inl_effect_outputs f fs i j /\ f.if_tvar = tn.t_var /\ inst_wf i /\
  step_inst_base i f.if_state = OK sp /\ step_inst_base j t = OK tp /\
  EVERY (\g. inl_reach_frame_ghost sites dyn g tG tt.t_var) (f::fs) /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
    inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint tt b SUBSET op_taint tn a) i.inst_operands j.inst_operands /\
  taint_var_bounded tt.t_var /\ inl_reach_shared_taint tn tt /\
  inl_reach_mem_taint lo sites dyn tn tt ==>
  let tn' = step_taint i f.if_state sp tn;
      tt' = step_taint j t tp tt;
      f' = f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
                     if_prov := step_prov PG f.if_prov i sp; if_tvar := tn'.t_var|>
  in inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites dyn tn' tt' /\
     EVERY (\g. inl_reach_frame_ghost sites dyn g (step_prov tPG tG j tp) tt'.t_var) (f'::fs)
Proof
  simp[inl_reach_mem_taint_demand] >> strip_tac >>
  conj_tac >- (irule inl_reach_memory_taint_shared >> metis_tac[]) >>
  conj_tac >- (drule_all_then strip_assume_tac inl_reach_empty_fresh >>
               irule inl_reach_memory_taint_mem >> simp[] >> metis_tac[]) >>
  irule (SIMP_RULE (srw_ss()) [] inl_reach_noptr_frame_ghost) >> simp[] >>
  drule inl_reach_memory_opcodes >> simp[MEM] >> strip_tac >>
  drule_all step_inst_base_fdom >> strip_tac >> simp[] >>
  drule inl_reach_memory_output_count >> simp[] >> strip_tac >>
  drule inl_reach_noptr_prov >> strip_tac >> simp[] >>
  irule inl_reach_memory_taint_out >> metis_tac[]
QED

Theorem inl_reach_memory_run[local]:
  inl_R lo D tn sites dyn ids (f::fs) t /\ f.if_tvar = tn.t_var /\
  inl_effect_outputs f fs i j /\
  inl_reach_memory_inputs (inl_memory_demand sites dyn lo {}) tn i f.if_state j t /\
  (!a b a' b'. inl_memory_demand sites dyn lo {} a b /\
    inl_memory_demand sites dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  step_inst fuel C' j t = OK tp ==>
  ?sp. step_inst 0 C i f.if_state = OK sp /\ step_inst_base i f.if_state = OK sp /\
    step_inst_base j t = OK tp /\ tp.vs_requests = t.vs_requests /\
    inl_R lo D (step_taint i f.if_state sp tn) sites dyn ids
      ((f with <|if_state := sp; if_occ := occurrence_step f.if_owner HP f.if_occ i sp;
        if_prov := step_prov PG f.if_prov i sp;
        if_tvar := (step_taint i f.if_state sp tn).t_var|>)::fs) tp
Proof
  strip_tac >> drule inl_reach_memory_opcodes >> strip_tac >> fs[] >>
  `tp.vs_requests = t.vs_requests` by
    (`~MEM j.inst_opcode [INVOKE;CALL;STATICCALL;DELEGATECALL;CREATE;CREATE2]` by simp[] >>
     fs[] >> drule_all step_inst_noninvoke_oracle >> simp[]) >>
  `step_inst_base j t = OK tp` by fs[step_inst_non_invoke] >>
  drule_all inl_reach_memory_effect >> simp[] >>
  disch_then (qspecl_then [`PG`,`HP`] mp_tac) >>
  disch_then (strip_assume_tac o MATCH_MP inl_reach_memory_base_ok) >>
  simp[step_inst_non_invoke] >> metis_tac[]
QED

(* All three constructions use the same source step: the guarded rule,
   the occurrence rule, and the relocation/annotation update. The target
   rule's witnesses are retained verbatim, not obtained by erasure. *)
Theorem inl_reach_next_memory:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  inl_reach_memory_inputs (inl_memory_demand w.rw_sites w.rw_dyn lo {})
    s.rc_taint s.rc_inst s.rc_state t.rc_inst t.rc_state /\
  (!a b a' b'. inl_memory_demand w.rw_sites w.rw_dyn lo {} a b /\
    inl_memory_demand w.rw_sites w.rw_dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint t.rc_taint b SUBSET op_taint s.rc_taint a)
    s.rc_inst.inst_operands t.rc_inst.inst_operands /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  tp.vs_requests = t.rc_state.vs_requests /\
  ?sp ni w'. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    inl_reach_aligned vs C C' lo D site
      (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov s.rc_params s.rc_prov s.rc_inst sp;
           rc_taint := step_taint s.rc_inst s.rc_state sp s.rc_taint|>)
      (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst tp;
           rc_taint := step_taint t.rc_inst t.rc_state tp t.rc_taint|>) w'
Proof
  strip_tac >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `a = w.rw_activation` >> qabbrev_tac `sites = w.rw_sites` >>
  qabbrev_tac `dyn = w.rw_dyn` >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `inl_reach_memory_inputs (inl_memory_demand sites dyn lo {})
     s.rc_taint s.rc_inst f.if_state t.rc_inst t.rc_state` by simp[] >>
  `inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site) (f::fs) t.rc_state` by
    ((qpat_assum `inl_R _ _ _ _ _ _ _ a.ia_state` mp_tac >> simp[] >> (bossLib.gvs []))) >>
  drule_all inl_reach_memory_run >>
  disch_then (qspecl_then [`s.rc_params`, `w.rw_occ_params`, `C`] strip_assume_tac) >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp /\
   step_inst_base s.rc_inst s.rc_state = OK sp` by
    (qpat_x_assum `step_inst 0 C s.rc_inst f.if_state = OK sp` mp_tac >>
     qpat_x_assum `step_inst_base s.rc_inst f.if_state = OK sp` mp_tac >>
     simp[]) >>
  simp[] >>
  drule_all inl_reach_memory_source_fetch >> strip_tac >>
  qexists_tac `ni` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tnew = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  qabbrev_tac `fnw = fp with if_state := sn` >>
  drule inl_reach_memory_opcodes >> simp[MEM] >> strip_tac >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`] >>
     drule_all guarded_frame_reachable_next >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H'` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `H'`] >>
     drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  drule_all_then strip_assume_tac inl_reach_memory_fixed_fields >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `sn`] >>
     irule inl_reach_memory_occurrence_next >>
     qexistsl_tac [`inl_memory_demand sites dyn lo {}`, `t.rc_inst`, `s.rc_state`,
                   `t.rc_state`, `s.rc_taint`] >> simp[]) >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fp::fs) tp` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ (_::_) tp` mp_tac >>
     simp[Abbr `fp`, Abbr `tn'`, Abbr `G'`, Abbr `H'`]) >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fnw::fs) tnew` by
    (drule inl_R_next_inst >>
     simp[next_inst_def, GSYM ADD1, Abbr `fp`, Abbr `fnw`, Abbr `sn`, Abbr `tnew`]) >>
  `EVERY (\g. inl_available g.if_var g.if_state t.rc_state) (f::fs)` by
    (qpat_x_assum `EVERY _ (f::fs)` mp_tac >> simp[]) >>
  `inl_available f.if_var sp tp /\ EVERY (\g. inl_available g.if_var g.if_state tp) fs` by
    (drule_all inl_reach_memory_available >> simp[]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tnew) (fnw::fs)` by
    (qpat_x_assum `inl_available f.if_var sp tp` mp_tac >>
     qpat_x_assum `EVERY (\g. inl_available g.if_var g.if_state tp) fs` mp_tac >>
     simp[Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnew`, EVERY_MEM,
          inl_available_def, lookup_var_def]) >>
  `~is_terminator a.ia_inst.inst_opcode /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
   step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    simp[Abbr `tnew`] >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_x_assum `active_inst s.rc_fn ni sn` mp_tac >> simp[Abbr `sn`]) >>
  drule_all inl_reach_memory_activation_advance >> strip_tac >>
  `a'.ia_state = tnew` by
    (qpat_x_assum `a'.ia_state = _` mp_tac >> simp[Abbr `tnew`]) >>
  `inl_site_frame_position site fnw fs a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs a'` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `fnw`, Abbr `fp`, Abbr `sn`]) >>
  `inl_site_boundary vs C C' lo D site
    (JointConfig s.rc_stack s.rc_params G' tn' s.rc_fn ni sn [] FEMPTY [] [])
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H' fnw fs a'
    w.rw_suspended sites dyn` by
    (irule inl_reach_memory_boundary_advance >>
     qpat_x_assum `EVERY (\g. inl_available g.if_var g.if_state tnew) (fnw::fs)` mp_tac >>
     simp[] >> strip_tac >>
     qexistsl_tac [`s.rc_prov`, `w.rw_occ`, `a`, `f`, `s.rc_inst`, `s.rc_state`, `s.rc_taint`] >>
     simp[Abbr `fnw`, Abbr `fp`, Abbr `sn`, Abbr `tnew`]) >>
  `taint_var_bounded t.rc_taint.t_var` by
    (qpat_assum `guarded_frame_reachable vs C' _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP guarded_frame_reachable_plain) >>
     disch_then (strip_assume_tac o MATCH_MP frame_reachable_taint_var_bounded) >> simp[]) >>
  `EVERY (\g. inl_reach_frame_ghost sites dyn g t.rc_prov t.rc_taint.t_var) (f::fs)` by simp[] >>
  `(inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites dyn tn' tt' /\
    inl_reach_frame_ghost sites dyn fp tG' tt'.t_var /\
    EVERY (\g. inl_reach_frame_ghost sites dyn g tG' tt'.t_var) fs)` by
    (drule_all inl_reach_memory_step_ghosts >>
     disch_then (qspecl_then [`t.rc_params`, `s.rc_params`, `w.rw_occ_params`] mp_tac) >>
     simp[LET_THM, Abbr `tn'`, Abbr `tt'`, Abbr `tG'`, Abbr `fp`, Abbr `G'`, Abbr `H'`]) >>
  `inl_reach_frame_ghost sites dyn fnw tG' tt'.t_var` by
    (qpat_x_assum `inl_reach_frame_ghost sites dyn fp _ _` mp_tac >>
     simp[inl_reach_frame_ghost_def, Abbr `fp`, Abbr `fnw`, Abbr `sn`]) >>
  qexists_tac `w with <|rw_frame := fnw; rw_occ := H'; rw_activation := a';
                        rw_coframes := fs; rw_sites := sites; rw_dyn := dyn|>` >>
  simp[]
QED

(* Expose the semantic successor before boundary packing so that the ordinary
   witness, including its occurrence update, is fixed by the actual transition. *)
Theorem inl_reach_next_memory_post:
  inl_site_layout C C' id ist ist' site /\ fn_entry_label site.site_callee = SOME lbl /\
  inl_reach_aligned vs C C' lo D site s t w /\ inl_reach_guarded vs C' t /\
  wf_function s.rc_fn /\ ALL_DISTINCT (fn_labels t.rc_fn) /\
  inst_wf s.rc_inst /\ inst_wf t.rc_inst /\
  inl_effect_outputs w.rw_frame w.rw_coframes s.rc_inst t.rc_inst /\
  inl_reach_memory_inputs (inl_memory_demand w.rw_sites w.rw_dyn lo {})
    s.rc_taint s.rc_inst s.rc_state t.rc_inst t.rc_state /\
  (!a b a' b'. inl_memory_demand w.rw_sites w.rw_dyn lo {} a b /\
    inl_memory_demand w.rw_sites w.rw_dyn lo {} a' b' ==> (a = a' <=> b = b')) /\
  LIST_REL (\a b. op_taint t.rc_taint b SUBSET op_taint s.rc_taint a)
    s.rc_inst.inst_operands t.rc_inst.inst_operands /\
  step_inst fuel C' t.rc_inst t.rc_state = OK tp /\
  active_inst t.rc_fn nj (tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx) ==>
  tp.vs_requests = t.rc_state.vs_requests /\
  ?sp ni. step_inst 0 C s.rc_inst s.rc_state = OK sp /\
    active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx) /\
    ni.inst_opcode <> PHI /\
    inl_reach_ordinary_post vs C C' lo D site s t w
      (s with <|rc_state := sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx;
           rc_inst := ni; rc_prov := step_prov s.rc_params s.rc_prov s.rc_inst sp;
           rc_taint := step_taint s.rc_inst s.rc_state sp s.rc_taint|>)
      (t with <|rc_state := tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx;
           rc_inst := nj; rc_prov := step_prov t.rc_params t.rc_prov t.rc_inst tp;
           rc_taint := step_taint t.rc_inst t.rc_state tp t.rc_taint|>)
      (occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp)
Proof
  strip_tac >>
  qabbrev_tac `f = w.rw_frame` >> qabbrev_tac `fs = w.rw_coframes` >>
  qabbrev_tac `a = w.rw_activation` >> qabbrev_tac `sites = w.rw_sites` >>
  qabbrev_tac `dyn = w.rw_dyn` >>
  fs[inl_reach_aligned_def, inl_reach_guarded_def, inl_reach_active_def] >>
  qpat_assum `inl_site_boundary _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [inl_site_boundary_def]) >>
  `inl_reach_memory_inputs (inl_memory_demand sites dyn lo {})
     s.rc_taint s.rc_inst f.if_state t.rc_inst t.rc_state` by simp[] >>
  `inl_R lo D s.rc_taint sites dyn (inl_site_clone_ids site) (f::fs) t.rc_state` by
    (qpat_assum `inl_R _ _ _ _ _ _ _ a.ia_state` mp_tac >> simp[] >> gvs[]) >>
  drule_all inl_reach_memory_run >>
  disch_then (qspecl_then [`s.rc_params`, `w.rw_occ_params`, `C`] strip_assume_tac) >>
  `step_inst 0 C s.rc_inst s.rc_state = OK sp /\
   step_inst_base s.rc_inst s.rc_state = OK sp` by
    (qpat_x_assum `step_inst 0 C s.rc_inst f.if_state = OK sp` mp_tac >>
     qpat_x_assum `step_inst_base s.rc_inst f.if_state = OK sp` mp_tac >> simp[]) >>
  simp[] >> drule_all inl_reach_memory_source_fetch >> strip_tac >>
  qexists_tac `ni` >>
  qabbrev_tac `sn = sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx` >>
  qabbrev_tac `tnew = tp with vs_inst_idx := SUC t.rc_state.vs_inst_idx` >>
  qabbrev_tac `tn' = step_taint s.rc_inst s.rc_state sp s.rc_taint` >>
  qabbrev_tac `tt' = step_taint t.rc_inst t.rc_state tp t.rc_taint` >>
  qabbrev_tac `G' = step_prov s.rc_params s.rc_prov s.rc_inst sp` >>
  qabbrev_tac `H' = occurrence_step w.rw_owner w.rw_occ_params w.rw_occ s.rc_inst sp` >>
  qabbrev_tac `tG' = step_prov t.rc_params t.rc_prov t.rc_inst tp` >>
  qabbrev_tac `fp = f with <|if_state := sp; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  qabbrev_tac `fnw = f with <|if_state := sn; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|>` >>
  drule inl_reach_memory_opcodes >> simp[MEM] >> strip_tac >>
  `inliner_allocation_fits vs C s.rc_inst s.rc_state` by
    simp[inliner_allocation_fits_def, dalloca_no_wrap_def] >>
  `guarded_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`] >>
     drule_all guarded_frame_reachable_next >> simp[]) >>
  `occ_frame_reachable vs C s.rc_stack s.rc_params G' tn' s.rc_fn ni sn
    w.rw_next w.rw_owner w.rw_occ_stack w.rw_births w.rw_occ_params H'` by
    (simp[Abbr `G'`, Abbr `tn'`, Abbr `sn`, Abbr `H'`] >>
     drule_all occ_frame_reachable_next >> simp[occurrence_sites_step_def]) >>
  drule_all_then strip_assume_tac inl_reach_memory_fixed_fields >>
  `occurrence_annotation_ok (dyn_floor C vs) w.rw_next w.rw_owner w.rw_occ_stack w.rw_births
    w.rw_occ_params H' s.rc_stack s.rc_params G' sn` by
    (simp[Abbr `G'`, Abbr `H'`, Abbr `sn`] >>
     irule inl_reach_memory_occurrence_next >>
     qexistsl_tac [`inl_memory_demand sites dyn lo {}`, `t.rc_inst`, `s.rc_state`,
                   `t.rc_state`, `s.rc_taint`] >> simp[]) >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fp::fs) tp` by
    (qpat_x_assum `inl_R _ _ _ _ _ _ (_::_) tp` mp_tac >>
     simp[Abbr `fp`, Abbr `tn'`, Abbr `G'`, Abbr `H'`]) >>
  `inl_R lo D tn' sites dyn (inl_site_clone_ids site) (fnw::fs) tnew` by
    (drule inl_R_next_inst >>
     simp[next_inst_def, GSYM ADD1, Abbr `fp`, Abbr `fnw`, Abbr `sn`, Abbr `tnew`]) >>
  `EVERY (\g. inl_available g.if_var g.if_state t.rc_state) (f::fs)` by
    (qpat_assum `a.ia_state = t.rc_state` (SUBST1_TAC o SYM) >> first_assum ACCEPT_TAC) >>
  `inl_available f.if_var sp tp /\ EVERY (\g. inl_available g.if_var g.if_state tp) fs` by
    (drule_all inl_reach_memory_available >> simp[]) >>
  `EVERY (\g. inl_available g.if_var g.if_state tnew) (fnw::fs)` by
    (qpat_x_assum `inl_available f.if_var sp tp` mp_tac >>
     qpat_x_assum `EVERY (\g. inl_available g.if_var g.if_state tp) fs` mp_tac >>
     simp[Abbr `fnw`, Abbr `sn`, Abbr `tnew`, EVERY_MEM,
          inl_available_def, lookup_var_def]) >>
  `~is_terminator a.ia_inst.inst_opcode /\ ALL_DISTINCT (fn_labels a.ia_fn) /\
   step_inst fuel C' a.ia_inst a.ia_state = OK tp /\
   active_inst a.ia_fn nj (tp with vs_inst_idx := SUC a.ia_state.vs_inst_idx)` by
    simp[Abbr `tnew`] >>
  `active_inst s.rc_fn ni (sp with vs_inst_idx := SUC s.rc_state.vs_inst_idx)` by
    (qpat_x_assum `active_inst s.rc_fn ni sn` mp_tac >> simp[Abbr `sn`]) >>
  drule_all inl_reach_memory_activation_advance >> strip_tac >>
  `a'.ia_state = tnew` by
    (qpat_x_assum `a'.ia_state = _` mp_tac >> simp[Abbr `tnew`]) >>
  `inl_site_frame_position site fnw fs a'` by
    (qpat_x_assum `inl_site_frame_position site (f with if_state := _) fs a'` mp_tac >>
     Cases_on `fs` >> simp[inl_site_frame_position_def, Abbr `fnw`, Abbr `sn`]) >>
  `taint_var_bounded t.rc_taint.t_var` by
    (qpat_assum `guarded_frame_reachable vs C' _ _ _ _ _ _ _`
       (mp_tac o MATCH_MP guarded_frame_reachable_plain) >>
     disch_then (strip_assume_tac o MATCH_MP frame_reachable_taint_var_bounded) >> simp[]) >>
  `EVERY (\g. inl_reach_frame_ghost sites dyn g t.rc_prov t.rc_taint.t_var) (f::fs)` by simp[] >>
  `inl_reach_shared_taint tn' tt' /\ inl_reach_mem_taint lo sites dyn tn' tt' /\
   inl_reach_frame_ghost sites dyn fp tG' tt'.t_var /\
   EVERY (\g. inl_reach_frame_ghost sites dyn g tG' tt'.t_var) fs` by
    (drule_all inl_reach_memory_step_ghosts >>
     disch_then (qspecl_then [`t.rc_params`, `s.rc_params`, `w.rw_occ_params`] mp_tac) >>
     simp[LET_THM, Abbr `tn'`, Abbr `tt'`, Abbr `tG'`, Abbr `fp`, Abbr `G'`, Abbr `H'`]) >>
  `inl_reach_frame_ghost sites dyn fnw tG' tt'.t_var` by
    (qpat_x_assum `inl_reach_frame_ghost sites dyn fp _ _` mp_tac >>
     simp[inl_reach_frame_ghost_def, Abbr `fp`, Abbr `fnw`, Abbr `sn`]) >>
  `a with <|ia_inst := nj; ia_state := tnew|> = a'` by
    simp[Once inl_activation_component_equality] >>
  `f with <|if_state := sn; if_occ := H'; if_prov := G'; if_tvar := tn'.t_var|> = fnw` by
    simp[Abbr `fnw`] >>
  qpat_assum `EVERY (\g. inl_available g.if_var g.if_state tnew) (fnw::fs)`
    (strip_assume_tac o SIMP_RULE pure_ss [EVERY_DEF]) >>
  simp[inl_reach_ordinary_post_def, inl_reach_ordinary_witness_def,
       inl_reach_guarded_def, inl_reach_active_def, Abbr `sn`, Abbr `tnew`]
QED
