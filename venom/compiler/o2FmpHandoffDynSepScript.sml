Theory o2FmpHandoffDynSep
Ancestors
  o2FmpHandoffFrame o2FmpLoweringHandoffDefs
  dftGasFromListTraceDefs decodeAbortDefs contextCodegenRel ptrDiscipline
  fmpStageRel fmpRestoreErase fmpRestoreErasePlan livenessDefs
  venomPassDispatcher venomPassSchedule irSupply
  venomExecSemantics venomState venomInst words finite_map list

Datatype:
  fmp_dyn_point = <|
    fdp_prefix : bytes32 list;
    fdp_sites : (num # num, num # num) fmap;
    fdp_lo : num;
    fdp_floor : num option;
    fdp_prov : (string, num # num) fmap;
    fdp_taint : taint;
    fdp_inst : instruction;
    fdp_source : venom_state;
    fdp_target : venom_state;
    fdp_restored : bool
  |>
End

Definition fmp_dyn_live_def:
  fmp_dyn_live fr pt =
    let s = pt.fdp_source in
    let is = case lookup_block s.vs_current_bb fr.hfr_fn.fn_blocks of
               NONE => [] | SOME bb => bb.bb_instructions in
      live_vars_at (liveness_analyze (strip_dalloca_restores fr.hfr_fn))
        s.vs_current_bb (fmp_erased_index is s.vs_inst_idx)
End

Definition fmp_dyn_expansion_def:
  fmp_dyn_expansion fr pt xs <=>
    (pt.fdp_inst.inst_opcode = DALLOCA /\ pt.fdp_restored /\
     ?ai ni mi bi sz plus31 mask aligned out.
       pt.fdp_inst.inst_operands = [sz] /\ pt.fdp_inst.inst_outputs = [out] /\
       xs = [mk_inst ai ADD [sz; Lit 31w] [plus31];
             mk_inst ni NOT [Lit 31w] [mask];
             mk_inst mi AND [Var plus31; Var mask] [aligned];
             mk_inst bi BUMP [Var fr.hfr_runner; Var aligned] [out; fr.hfr_runner]]) \/
    (pt.fdp_inst.inst_opcode = RETPC_PARAM /\
     (MAP (\i. i.inst_opcode) xs = [RETPC_PARAM] \/
      MAP (\i. i.inst_opcode) xs = [FMP_PARAM; RETPC_PARAM])) \/
    (~pt.fdp_restored /\ ?id v. xs = [mk_inst id ASSIGN [Var v] [fr.hfr_runner]])
End

Definition fmp_dyn_visit_def:
  fmp_dyn_visit fr D pt ((path,d,id),g',i,t) <=>
    path = [] /\ g' = fr.hfr_fn' /\ id = i.inst_id /\
    fmp_handoff_frame_pre fr pt.fdp_restored D pt.fdp_prefix pt.fdp_sites
      pt.fdp_lo pt.fdp_floor pt.fdp_prov pt.fdp_taint pt.fdp_inst
      (fmp_handoff_align pt.fdp_source pt.fdp_target) pt.fdp_target /\
    (fr.hfr_filling = pt.fdp_prefix ++ pt.fdp_source.vs_gas_readings \/
     pt.fdp_source.vs_gas_readings = [] /\ isPREFIX fr.hfr_filling pt.fdp_prefix /\
     EVERY ($= 0w) (DROP (LENGTH fr.hfr_filling) pt.fdp_prefix)) /\
    t.vs_current_bb = pt.fdp_target.vs_current_bb /\
    ?bb. lookup_block t.vs_current_bb g'.fn_blocks = SOME bb /\
      get_instruction bb t.vs_inst_idx = SOME i /\
      ((t = pt.fdp_target /\
        (i = pt.fdp_inst \/ (i.inst_opcode = INVOKE /\ pt.fdp_inst.inst_opcode = INVOKE))) \/
       (?xs. fmp_dyn_expansion fr pt xs /\
         TAKE (LENGTH xs) (DROP pt.fdp_target.vs_inst_idx bb.bb_instructions) = xs /\
         pt.fdp_target.vs_inst_idx <= t.vs_inst_idx /\
         t.vs_inst_idx < pt.fdp_target.vs_inst_idx + LENGTH xs /\
         !k. fmp_target_run k fr.hfr_target g'.fn_name pt.fdp_target
               (t.vs_inst_idx - pt.fdp_target.vs_inst_idx) t) \/
       ((?bound id. i = mk_inst id INITIAL_FMP [Lit bound] [fr.hfr_runner]) /\
        !k. fmp_target_run k fr.hfr_target g'.fn_name t 1 pt.fdp_target) \/
       (?first last. revert_forward_pair bb first last /\
          first = pt.fdp_target.vs_inst_idx /\ first <= t.vs_inst_idx /\
          t.vs_inst_idx <= last) \/
       pure_decode_run (DROP t.vs_inst_idx bb.bb_instructions) t)
End

Definition fmp_dyn_entry_def:
  fmp_dyn_entry rpolicy observed sp out fr D gs0 G tn p fl ei s t <=>
    lookup_function fr.hfr_fn.fn_name fr.hfr_source.ctx_functions = SOME fr.hfr_fn /\
    lookup_function fr.hfr_fn.fn_name fr.hfr_target.ctx_functions = SOME fr.hfr_fn' /\
    fn_pass_step rpolicy (CFP_Simple VP_FmpLowering) observed sp fr.hfr_fn out /\
    out.fpo_function = fr.hfr_fn' /\
    fmp_lowering_view fr.hfr_target fr.hfr_fn observed /\
    fmp_stretch_callees fr.hfr_del fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp
      fr.hfr_eom fr.hfr_fn /\
    fr.hfr_context = observed.cu_context /\ fr.hfr_runner = FST (fresh_ir_var sp) /\
    fmp_stage_lowered fr.hfr_infos fr.hfr_context fr.hfr_runner fr.hfr_fn fr.hfr_fn' /\
    fmp_stretch_root D fr.hfr_source fr.hfr_target fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom gs0 /\
    fr.hfr_filling = gs0 /\
    fmp_stretch_entry D fr.hfr_source (fmp_src_root fr.hfr_root fr.hfr_raw_fmp gs0)
      fr.hfr_root fr.hfr_raw_fmp fr.hfr_eom fr.hfr_entry_sites fr.hfr_entry_lo
      fr.hfr_stack fr.hfr_params G tn p fl fr.hfr_fn fr.hfr_fn' ei s t
End

Definition fmp_dyn_live_generation_def:
  fmp_dyn_live_generation fr pt R gen <=>
    ?v. MEM v (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars v = SOME gen
End

Definition fmp_dyn_generation_map_def:
  fmp_dyn_generation_map fr pt R rmap <=>
    (!gen c z. FLOOKUP R.re_sites gen = SOME (c,z) ==>
       ?b. FLOOKUP rmap gen = SOME (b,z) /\
           fmp_frame_base (w2n fr.hfr_raw_fmp) fr.hfr_stack <= b) /\
    (!v gen. MEM v (fmp_dyn_live fr pt) /\ FLOOKUP R.re_vars v = SOME gen ==>
       ?b c z. FLOOKUP R.re_sites gen = SOME (c,z) /\ FLOOKUP rmap gen = SOME (b,z) /\
         FLOOKUP pt.fdp_prov v = SOME (b,z) /\
         (0 < z ==> ?did. FLOOKUP pt.fdp_sites (b,z) = SOME (c,did))) /\
    (!g1 g2 b z. 0 < z /\ fmp_dyn_live_generation fr pt R g1 /\
       fmp_dyn_live_generation fr pt R g2 /\ FLOOKUP rmap g1 = SOME (b,z) /\
       FLOOKUP rmap g2 = SOME (b,z) ==> g1 = g2)
End

Definition fmp_dyn_visit_map_def:
  fmp_dyn_visit_map fr pt vs k a rmap <=>
    a < LENGTH vs /\ SND (SND (SND (EL a vs))) = pt.fdp_target /\
    (o2DynRootsDefs$roots_at vs k).re_sites = (o2DynRootsDefs$roots_at vs a).re_sites /\
    fmp_dyn_generation_map fr pt (o2DynRootsDefs$roots_at vs a) rmap /\
    (!gen c z. o2FmpLoweringHandoffDefs$gen_demanded vs k gen /\
       FLOOKUP (o2DynRootsDefs$roots_at vs k).re_sites gen = SOME (c,z) ==>
       fmp_dyn_live_generation fr pt (o2DynRootsDefs$roots_at vs a) gen)
End
