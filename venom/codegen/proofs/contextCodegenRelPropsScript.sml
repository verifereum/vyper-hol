(* Boundary lemmas for context-wide code-generation memory relations. *)

Theory contextCodegenRelProps
Ancestors
  contextCodegenRel planSpillBounds codegenRel memLocDefs venomWf venomState words
  venomInst

Theorem lookup_instruction_active:
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst ==>
  active_inst fn inst s
Proof
  simp[active_inst_def, get_instruction_def] >>
  qspec_tac (`fn.fn_blocks`, `bbs`) >>
  Induct >> simp[lookup_block_def, listTheory.FIND_thm] >>
  rw[] >> gvs[]
  >- (qexists_tac `bb` >> simp[]) >>
  fs[lookup_block_def] >> metis_tac[]
QED

(* ===== Visited-instruction invariant interface ===== *)

(* The analysis access descriptor denotes an actual byte range once the
   well-formed instruction's operands have all been evaluated. *)
Theorem source_memory_access_ranges:
  !inst s vals ops off len size_op.
    inst_wf inst /\ eval_operands inst.inst_operands s = SOME vals /\
    ops.iao_max_size = SOME size_op /\
    eval_operand ops.iao_ofst s = SOME off /\
    eval_operand size_op s = SOME len ==>
    (mem_read_ops inst = SOME ops ==>
       MEM (w2n off,w2n len) (source_memory_read_ranges inst s)) /\
    (mem_write_ops inst = SOME ops ==>
       MEM (w2n off,w2n len) (source_memory_write_ranges inst s))
Proof
  rpt strip_tac >>
  gvs[mem_read_ops_def, mem_write_ops_def, AllCaseEqs()] >>
  gvs[source_memory_read_ranges_def, source_memory_write_ranges_def,
      memory_range_of_operands_def, fixed_source_write_range_def,
      sized_source_write_range_def, eval_operands_def, eval_operand_def,
      wordsTheory.dimword_def, fcpLib.INDEX_CONV ``dimindex (:256)``,
      AllCaseEqs()] >>
  gvs[inst_wf_def, eval_operands_def, eval_operand_def, AllCaseEqs()] >>
  `IS_SOME (eval_operands (DROP 2 (REVERSE rest)) s)` by
    (irule (iffRL eval_operands_IS_SOME_EVERY) >>
     irule rich_listTheory.EVERY_DROP >>
     simp[rich_listTheory.EVERY_REVERSE] >>
     simp[GSYM eval_operands_IS_SOME_EVERY]) >>
  Cases_on `REVERSE rest` >> gvs[] >>
  rename1 `REVERSE rest = h::t` >>
  Cases_on `t` >> gvs[] >>
  Cases_on `eval_operands (DROP 2 (REVERSE rest)) s` >> gvs[]
QED

Theorem fn_entry_inv_active:
  fn_entry_inv Inv ctx fn s /\ enters_block fn s s1 /\
  active_inst fn inst s1 ==> Inv ctx fn inst s1
Proof
  simp[fn_entry_inv_def] >> metis_tac[]
QED

Theorem reachability_closed_next:
  reachability_closed Inv ctx /\ Inv ctx fn inst s /\
  active_inst fn inst s /\ ~is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst s = OK s' /\
  active_inst fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx) ==>
  Inv ctx fn inst' (s' with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[reachability_closed_def] >> metis_tac[]
QED

Theorem reachability_closed_block:
  reachability_closed Inv ctx /\ Inv ctx fn inst s /\
  active_inst fn inst s /\ is_terminator inst.inst_opcode /\
  step_inst fuel ctx inst s = OK s' /\ ~s'.vs_halted /\
  enters_block fn s' s1 /\ active_inst fn inst' s1 ==>
  Inv ctx fn inst' s1
Proof
  simp[reachability_closed_def] >> metis_tac[]
QED

Theorem reachability_closed_callee:
  reachability_closed Inv ctx /\ Inv ctx caller invoke s /\
  active_inst caller invoke s /\ invoke.inst_opcode = INVOKE /\
  decode_invoke invoke = SOME (nm,ops) /\
  lookup_function nm ctx.ctx_functions = SOME callee /\
  eval_operands ops s = SOME args /\ setup_callee callee args s = SOME cs ==>
  fn_entry_inv Inv ctx callee cs
Proof
  simp[reachability_closed_def] >> metis_tac[]
QED

(* Invariants combine pointwise. *)
Theorem fn_entry_inv_conj:
  !I1 I2 ctx fn s.
    fn_entry_inv I1 ctx fn s /\ fn_entry_inv I2 ctx fn s ==>
    fn_entry_inv (\c f i s. I1 c f i s /\ I2 c f i s) ctx fn s
Proof
  rw[fn_entry_inv_def]
QED

Theorem reachability_closed_conj:
  !I1 I2 ctx.
    reachability_closed I1 ctx /\ reachability_closed I2 ctx ==>
    reachability_closed (\c f i s. I1 c f i s /\ I2 c f i s) ctx
Proof
  simp[reachability_closed_def, fn_entry_inv_def] >> rpt strip_tac >>
  metis_tac[]
QED

Theorem codegen_reachability_package_entry:
  codegen_reachability_package Inv ctx vs ==>
  reachability_closed Inv ctx /\
  ?name fn lbl.
    ctx.ctx_entry = SOME name /\
    lookup_function name ctx.ctx_functions = SOME fn /\
    fn_entry_label fn = SOME lbl /\
    fn_entry_inv Inv ctx fn
      (vs with <| vs_prev_bb := NONE; vs_current_bb := lbl; vs_inst_idx := 0 |> )
Proof
  simp[codegen_reachability_package_def]
QED

Theorem codegen_reachability_package_conj:
  codegen_reachability_package Inv1 ctx vs /\
  codegen_reachability_package Inv2 ctx vs ==>
  codegen_reachability_package (\c f i s. Inv1 c f i s /\ Inv2 c f i s) ctx vs
Proof
  rw[codegen_reachability_package_def]
  >- metis_tac[reachability_closed_conj]
  >> metis_tac[fn_entry_inv_conj, optionTheory.SOME_11]
QED

Theorem codegen_context_obligations_mono:
  (!fn inst s. Inv2 ctx fn inst s ==> Inv1 ctx fn inst s) /\
  codegen_context_obligations Inv1 ctx cp ==>
  codegen_context_obligations Inv2 ctx cp
Proof
  simp[codegen_context_obligations_def, codegen_memory_obligations_def] >>
  metis_tac[]
QED

Theorem codegen_context_obligations_conj:
  codegen_context_obligations Inv1 ctx cp ==>
  codegen_context_obligations (\c f i s. Inv1 c f i s /\ Inv2 c f i s) ctx cp
Proof
  strip_tac >> irule codegen_context_obligations_mono >>
  qexists_tac `Inv1` >> simp[]
QED

(* ===== Context spill boundaries ===== *)

Theorem context_spill_byte_of_region:
  MEM r cp.cp_regions /\
  r.sr_spill_base <= i /\ i < r.sr_spill_end ==>
  context_spill_byte cp i
Proof
  simp[context_spill_byte_def] >> metis_tac[]
QED

Theorem context_spill_byte_cases:
  context_spill_byte cp i ==>
  ?r. MEM r cp.cp_regions /\
      r.sr_spill_base <= i /\ i < r.sr_spill_end
Proof
  simp[context_spill_byte_def]
QED

Theorem generated_local_spill_byte_in_context:
  generate_context_plan ctx = SOME cp /\
  MEM r cp.cp_regions /\
  region_spill_access r off /\
  off <= i /\ i < off + 32 ==>
  context_spill_byte cp i
Proof
  rpt strip_tac >>
  `r.sr_spill_base <= off /\ off + 32 <= r.sr_spill_end` by
    (drule generate_context_plan_access_bounded >>
     simp[listTheory.EVERY_MEM] >> metis_tac[]) >>
  simp[context_spill_byte_def] >>
  qexists `r` >> simp[] >> decide_tac
QED

Theorem generated_spill_access_context_boundary:
  generate_context_plan ctx = SOME cp /\
  MEM r cp.cp_regions /\
  region_spill_access r off /\
  off <= i /\ i < off + 32 ==>
  (r.sr_spill_base <= off /\ off + 32 <= r.sr_spill_end) /\
  context_spill_byte cp i
Proof
  rpt gen_tac >> strip_tac >>
  conj_tac
  >- (drule generate_context_plan_access_bounded >>
      simp[listTheory.EVERY_MEM] >> metis_tac[])
  >> metis_tac[generated_local_spill_byte_in_context]
QED

Theorem context_spill_step_safe_local:
  MEM r cp.cp_regions /\ context_spill_step_safe cp vs vs' ==>
  step_mem_safe
    <|sa_spill_base := r.sr_spill_base;
      sa_next_offset := r.sr_spill_end;
      sa_free_slots := slots|> vs vs'
Proof
  rw[context_spill_step_safe_def, step_mem_safe_def] >>
  first_x_assum irule >>
  simp[context_spill_byte_def] >>
  qexists `r` >> simp[]
QED

(* The local allocator may grow within its context-owned region.  Every
   source read still avoids the whole local spill interval. *)
Theorem context_source_memory_reads_disjoint_local:
  !cp inst vs r alloc.
    source_memory_reads_disjoint cp inst vs /\
    MEM r cp.cp_regions /\
    r.sr_spill_base <= alloc.sa_spill_base /\
    alloc.sa_next_offset <= r.sr_spill_end ==>
    !i. source_memory_read_byte inst vs i ==>
        ~(alloc.sa_spill_base <= i /\ i < alloc.sa_next_offset)
Proof
  rpt strip_tac >>
  fs[source_memory_reads_disjoint_def, source_memory_read_byte_def,
     listTheory.EVERY_MEM] >>
  rename1 `byte_in_memory_range rng i` >> PairCases_on `rng` >>
  fs[byte_in_memory_range_def] >>
  first_x_assum drule >> simp[] >>
  qexists_tac `r` >> simp[]
QED

Theorem codegen_memory_obligations_local_reads:
  codegen_memory_obligations Inv ctx cp /\
  Inv ctx fn inst vs /\ MEM fn ctx.ctx_functions /\
  MEM inst (fn_insts fn) /\ ~in_revert_forward fn vs /\
  ~decode_read_at fn inst vs /\
  MEM r cp.cp_regions /\
  r.sr_spill_base <= alloc.sa_spill_base /\
  alloc.sa_next_offset <= r.sr_spill_end ==>
  !i. source_memory_read_byte inst vs i ==>
      ~(alloc.sa_spill_base <= i /\ i < alloc.sa_next_offset)
Proof
  rpt gen_tac >> strip_tac >>
  `source_memory_reads_disjoint cp inst vs` by
    (fs[codegen_memory_obligations_def] >> metis_tac[]) >>
  mp_tac (Q.ISPECL [`cp:context_plan`,`inst:instruction`,`vs:venom_state`,
    `r:spill_region`,`alloc:spill_alloc`]
    context_source_memory_reads_disjoint_local) >>
  (impl_tac >- asm_rewrite_tac []) >> simp[]
QED

Theorem local_memory_rel_context:
  MEM r cp.cp_regions /\
  memory_rel
    <|sa_spill_base := r.sr_spill_base;
      sa_next_offset := r.sr_spill_end;
      sa_free_slots := slots|> vm am ==>
  context_memory_rel cp vm am
Proof
  rw[memory_rel_def, context_memory_rel_def] >>
  first_x_assum irule >>
  CCONTR_TAC >> gvs[] >>
  qpat_x_assum `~context_spill_byte cp i` mp_tac >>
  simp[context_spill_byte_def] >>
  qexists `r` >> simp[]
QED

(* The ambient relation has no active-function parameter, so changing from
   any planned caller region to any planned callee region preserves it. *)
Theorem context_memory_rel_active_function_change:
  MEM caller_region cp.cp_regions /\
  MEM callee_region cp.cp_regions /\
  context_memory_rel cp vm am ==>
  context_memory_rel cp vm am
Proof
  simp[]
QED


(* A nonempty direct footprint can only come from an opcode whose source
   semantics performs byte-memory writes.  INVOKE is deliberately absent:
   it is an aggregate nested execution covered by the context invariant. *)
Theorem source_memory_write_ranges_opcode_coverage:
  source_memory_write_ranges inst vs <> [] ==>
  inst.inst_opcode = MSTORE \/ inst.inst_opcode = MSTORE8 \/
  inst.inst_opcode = ISTORE \/ inst.inst_opcode = MCOPY \/
  inst.inst_opcode = CALLDATACOPY \/
  inst.inst_opcode = RETURNDATACOPY \/
  inst.inst_opcode = DLOADBYTES \/ inst.inst_opcode = CODECOPY \/
  inst.inst_opcode = EXTCODECOPY \/ inst.inst_opcode = CALL \/
  inst.inst_opcode = STATICCALL \/ inst.inst_opcode = DELEGATECALL \/
  inst.inst_opcode = DRET
Proof
  Cases_on `inst.inst_opcode` >>
  simp[source_memory_write_ranges_def]
QED

Theorem source_memory_write_ranges_INVOKE[simp]:
  source_memory_write_ranges (inst with inst_opcode := INVOKE) vs = []
Proof
  simp[source_memory_write_ranges_def]
QED

Theorem INVOKE_not_pre_codegen_opcode:
  ~is_pre_codegen_opcode INVOKE
Proof
  simp[stackPlanGenTheory.is_pre_codegen_opcode_def,
       stackPlanGenTheory.is_unlowered_internal_call_opcode_def,
       stackPlanGenTheory.is_unlowered_fmp_opcode_def,
       venomInstTheory.is_raw_fmp_opcode_def]
QED

Theorem source_memory_writes_disjoint_range_excludes_spill:
  source_memory_writes_disjoint alloc inst vs /\
  MEM (off,len) (source_memory_write_ranges inst vs) /\
  alloc.sa_spill_base <= i /\ i < alloc.sa_next_offset ==>
  ~(off <= i /\ i < off + len)
Proof
  rw[source_memory_writes_disjoint_def, listTheory.EVERY_MEM] >>
  first_x_assum drule >> disch_tac >> gvs[] >> decide_tac
QED
(* Generic preservation boundary for the live spill relation.  Writer-specific
   proofs need only show that operand meanings and each live 32-byte spill
   window are unchanged; they need not unfold plan_spill_rel. *)
Theorem plan_spill_rel_preserved:
  plan_spill_rel lo vs spilled am /\
  (!op. op IN FDOM spilled ==>
        operand_val vs' lo op = operand_val vs lo op) /\
  (!op off. FLOOKUP spilled op = SOME off ==>
     word_of_bytes T (0w:bytes32) (TAKE 32 (DROP off am')) =
     word_of_bytes T (0w:bytes32) (TAKE 32 (DROP off am))) ==>
  plan_spill_rel lo vs' spilled am'
Proof
  rw[plan_spill_rel_def] >>
  qpat_x_assum `!op off. FLOOKUP spilled op = SOME off ==> _`
    (qspecl_then [`op`,`off`] mp_tac) >>
  simp[] >> strip_tac >>
  `op IN FDOM spilled` by fs[finite_mapTheory.FLOOKUP_DEF] >>
  qpat_assum `!op. op IN FDOM spilled ==> _`
    (qspec_then `op` assume_tac) >>
  metis_tac[]
QED
(* Generic bytewise transfer for memory_rel.  A matched source/assembly write
   may change bytes in its range; all other bytes are inherited from the old
   relation.  Concrete writer lemmas discharge these three small premises. *)
Theorem memory_rel_preserved_matched_write:
  memory_rel alloc vm am /\
  (!i. ~(off <= i /\ i < off + len) ==>
       read_byte i vm' = read_byte i vm) /\
  (!i. ~(off <= i /\ i < off + len) ==>
       read_byte i am' = read_byte i am) /\
  (!i. off <= i /\ i < off + len ==>
       read_byte i vm' = read_byte i am') ==>
  memory_rel alloc vm' am'
Proof
  rw[memory_rel_def] >>
  Cases_on `off <= i /\ i < off + len`
  >- metis_tac[]
  >> metis_tac[]
QED

Theorem context_reads_local:
  !cp inst vs r alloc. source_memory_reads_disjoint cp inst vs /\ MEM r cp.cp_regions /\
  r.sr_spill_base <= alloc.sa_spill_base /\
  alloc.sa_next_offset <= r.sr_spill_end ==>
  EVERY (\(off,len). len = 0 \/ off + len <= alloc.sa_spill_base \/
                       alloc.sa_next_offset <= off \/
                       alloc.sa_next_offset <= alloc.sa_spill_base)
    (source_memory_read_ranges inst vs)
Proof
  rpt gen_tac >> simp[source_memory_reads_disjoint_def, listTheory.EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM rng (source_memory_read_ranges inst vs)` >>
  PairCases_on `rng` >> simp[] >>
  qpat_x_assum `!e. MEM e _ ==> _` drule >> simp[] >>
  strip_tac >> gvs[] >> first_x_assum drule >> decide_tac
QED

Theorem context_writes_local:
  !cp inst vs r alloc. context_source_memory_writes_disjoint cp inst vs /\ MEM r cp.cp_regions /\
  r.sr_spill_base <= alloc.sa_spill_base /\
  alloc.sa_next_offset <= r.sr_spill_end ==>
  source_memory_writes_disjoint alloc inst vs
Proof
  rpt gen_tac >> simp[context_source_memory_writes_disjoint_def,
       source_memory_writes_disjoint_def, listTheory.EVERY_MEM] >> rpt strip_tac >>
  rename1 `MEM rng (source_memory_write_ranges inst vs)` >>
  PairCases_on `rng` >> simp[] >>
  qpat_x_assum `!e. MEM e _ ==> _` drule >> simp[] >>
  strip_tac >> gvs[] >> first_x_assum drule >> decide_tac
QED

Theorem context_source_memory_writes_disjoint_local:
  MEM r cp.cp_regions /\
  context_source_memory_writes_disjoint cp inst vs ==>
  source_memory_writes_disjoint
    <|sa_spill_base := r.sr_spill_base;
      sa_next_offset := r.sr_spill_end;
      sa_free_slots := slots|> inst vs
Proof
  rw[context_source_memory_writes_disjoint_def,
     source_memory_writes_disjoint_def, listTheory.EVERY_MEM] >>
  first_x_assum drule >>
  PairCases_on `e` >> simp[] >> metis_tac[]
QED

(* Backwards traversal of ASSIGN copies; instruction lists are latest first. *)
Theorem resolve_block_assigns_nonvar[simp]:
  (!xs w. resolve_block_assigns xs (Lit w) = Lit w) /\
  (!xs l. resolve_block_assigns xs (Label l) = Label l)
Proof
  conj_tac >> Cases >> simp[resolve_block_assigns_def]
QED

Theorem step_back_assign_no_write:
  (case op of Var v => ~MEM v inst.inst_outputs | _ => T) ==>
  step_back_assign inst op = SOME op
Proof
  Cases_on `op` >> simp[step_back_assign_def]
QED

Theorem resolve_block_assigns_no_write:
  EVERY (\a. case op of Var v => ~MEM v a.inst_outputs | _ => T) xs ==>
  resolve_block_assigns xs op = op
Proof
  Cases_on `op` >> Induct_on `xs` >> simp[resolve_block_assigns_def]
QED

Theorem step_back_assign_copy:
  inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [v] /\
  inst.inst_operands = [src] ==>
  step_back_assign inst op = SOME (if op = Var v then src else op)
Proof
  Cases_on `op` >> simp[step_back_assign_def] >> metis_tac[]
QED

Theorem resolve_block_assigns_copy_cons:
  inst.inst_opcode = ASSIGN /\ inst.inst_outputs = [v] /\
  inst.inst_operands = [src] ==>
  resolve_block_assigns (inst::xs) op =
    resolve_block_assigns xs (if op = Var v then src else op)
Proof
  Cases_on `op` >> simp[resolve_block_assigns_def] >> metis_tac[]
QED

Theorem resolve_block_assigns_copy_append:
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) xs ==>
  resolve_block_assigns (xs ++ ys) op =
    resolve_block_assigns ys (resolve_block_assigns xs op)
Proof
  qid_spec_tac `op` >> Induct_on `xs`
  >- simp[resolve_block_assigns_def]
  >> simp[] >> rpt strip_tac
  >> gvs[listTheory.LENGTH_EQ_NUM_compute]
  >> drule_all resolve_block_assigns_copy_cons
  >> disch_then (fn th => rewrite_tac[th])
  >> simp[]
QED

Theorem same_after_assigns_refl[simp]:
  same_after_assigns xs op op
Proof
  Cases_on `xs` >> simp[same_after_assigns_def]
QED

Theorem same_after_assigns_copy_prefix:
  EVERY (\a. a.inst_opcode = ASSIGN /\ LENGTH a.inst_outputs = 1 /\
              LENGTH a.inst_operands = 1) xs /\
  same_after_assigns ys (resolve_block_assigns xs p)
                        (resolve_block_assigns xs q) ==>
  same_after_assigns (xs ++ ys) p q
Proof
  map_every qid_spec_tac [`q`,`p`] >> Induct_on `xs`
  >- simp[resolve_block_assigns_def]
  >> rpt gen_tac >> strip_tac
  >> gvs[listTheory.LENGTH_EQ_NUM_compute]
  >> Cases_on `p = q` >- simp[]
  >> drule_all step_back_assign_copy
  >> disch_then (fn th => simp[same_after_assigns_def, th])
  >> first_x_assum irule
  >> drule_all resolve_block_assigns_copy_cons
  >> disch_then (fn th => gvs[th])
QED

Theorem step_back_assign_preserves_vars:
  (!v. op = Var v ==> v IN P) /\
  (!v. MEM (Var v) inst.inst_operands ==> v IN P) /\
  step_back_assign inst op = SOME op' ==>
  (!v. op' = Var v ==> v IN P)
Proof
  Cases_on `op` >> simp[step_back_assign_def] >> rpt strip_tac >>
  gvs[AllCaseEqs()] >>
  gvs[listTheory.LENGTH_EQ_NUM_compute] >> metis_tac[listTheory.MEM]
QED

Theorem resolve_block_assigns_preserves_vars:
  !xs op P.
  (!v. op = Var v ==> v IN P) /\
  EVERY (\inst. !v. MEM (Var v) inst.inst_operands ==> v IN P) xs ==>
  (!v. resolve_block_assigns xs op = Var v ==> v IN P)
Proof
  Induct >> simp[resolve_block_assigns_def] >> rpt gen_tac >> strip_tac >>
  Cases_on `op` >> simp[Once resolve_block_assigns_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  gvs[listTheory.LENGTH_EQ_NUM_compute]
  >- (rename1 `h.inst_operands = [operand]` >>
      first_x_assum (qspecl_then [`operand`, `P`] mp_tac) >> simp[]) >>
  first_x_assum (qspecl_then [`Var s`, `P`] mp_tac) >> simp[]
QED
