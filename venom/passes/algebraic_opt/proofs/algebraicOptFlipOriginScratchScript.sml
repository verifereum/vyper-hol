(*
 * Scratch: what the comparator flip of one visit does to the instructions whose
 * operand count and first operand the arity row reads.
 *)
Theory algebraicOptFlipOriginScratch
Ancestors
  algebraicOptDefs algebraicOptWfProofs venomInst venomWf list pred_set

(* g is the function with the visit's output out put in.  Consumer:
   ao_arity_main; the second part is its arity_origin with g as the source. *)
Theorem ao_cmp_flip_function_protected_origin:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  EVERY inst_wf (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) s out g = (g',s') ==>
  EVERY inst_wf (fn_insts g') /\
  EVERY (\j.
    MEM j.inst_opcode [INVOKE; PARAM; FMP_PARAM; DLOAD] ==>
    ?i. MEM i (fn_insts g) /\ i.inst_opcode = j.inst_opcode /\
        TAKE 1 i.inst_operands = TAKE 1 j.inst_operands /\
        LENGTH i.inst_operands = LENGTH j.inst_operands) (fn_insts g')
Proof
  strip_tac >>
  drule_then strip_assume_tac algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_cases
  >- (gvs[EVERY_MEM] >> rpt strip_tac >>
      rename1 `MEM j (fn_insts g)` >> qexists_tac `j` >> simp[]) >>
  gvs[] >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,
       EVERY_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  conj_tac
  >- (rpt strip_tac >>
      rename1 `MEM j (ao_cmp_flip_apply_inst flips removes named i)` >>
      `inst_wf i` by fs[EVERY_MEM] >>
      drule_all ao_cmp_flip_apply_inst_wf >>
      simp[EVERY_MEM] >> disch_then (qspec_then `j` mp_tac) >> simp[]) >>
  rpt gen_tac >> strip_tac >> disch_tac >>
  rename1 `MEM j (ao_cmp_flip_apply_inst flips removes named i)` >>
  drule_all_then strip_assume_tac ao_cmp_flip_scan_lookup_safety >>
  `j = i` suffices_by (disch_then SUBST1_TAC >> qexists_tac `i` >> simp[]) >>
  Cases_on `ALOOKUP flips i.inst_id`
  >- (Cases_on `MEM i.inst_id removes`
      >- gvs[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named i.inst_id`
      >- gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named _ = SOME hit` >> PairCases_on `hit` >>
      drule_all algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_key >>
      strip_tac >>
      Cases_on `ALOOKUP inserts i.inst_id`
      >- gvs[alistTheory.ALOOKUP_NONE] >>
      rename1 `ALOOKUP inserts _ = SOME request` >> PairCases_on `request` >>
      `i.inst_opcode = ASSERT` by res_tac >>
      gvs[ao_cmp_flip_apply_inst_def]) >>
  rename1 `ALOOKUP flips _ = SOME hit` >> PairCases_on `hit` >>
  res_tac >>
  gvs[ao_cmp_flip_apply_inst_def, passSharedDefsTheory.is_comparator_def]
QED
