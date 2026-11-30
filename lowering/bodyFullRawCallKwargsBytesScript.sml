(* The existing payload remains robust across keyword evaluation. *)
Theory bodyFullRawCallKwargsBytes
Ancestors
  exprSimRawCall representationCleanPtr abiDecodeStaticProps
  bodyPtrDefs loweringPosts compileEnv
  exprSimHypsDefs[qualified] localPathLengthSeparationMods[qualified] exprSimPrecompiles exprSimProps

Theorem raw_call_kwargs_bytes_frame:
  expr_sim_inv_mods mods cenv cx env es /\
  expr_val_at cenv cx (BaseT(BytesT(Dynamic cap))) sa sd es (BytesV bs) data s /\
  evaluate_type (get_tenv cx) (BaseT(BytesT(Dynamic cap))) =
    SOME(BaseTV(BytesT(Dynamic cap))) /\
  eval_operand data s = SOME(n2w b) /\ b < dimword(:256) /\
  (!mem. mem_agree_outside tn.t_mem s.vs_memory mem ==>
    mem_bytes_at (b+32) (LENGTH bs) mem = bs) /\
  sd.cs_next_id <= sk.cs_next_id /\
  typed_args_post H ctx func cenv cx es sk s es' kws xs vs t /\
  ghost_kept_at lo cenv es sk G tn s G' tn' ==>
  (!mem. mem_agree_outside tn'.t_mem t.vs_memory mem ==>
    mem_bytes_at (b+32) (LENGTH bs) mem = bs)
Proof
  strip_tac >>
  `mem_bytes_at (b+32) (LENGTH bs) s.vs_memory = bs` by
    (qpat_assum `!mem. mem_agree_outside tn.t_mem _ _ ==> _`
       (qspec_then `s.vs_memory` mp_tac) >> simp[mem_agree_outside_def]) >>
  drule robust_mem_bytes_at_clean >> strip_tac >>
  `wb_frame cenv es es' sk s t` by fs[typed_args_post_def] >>
  `mem_bytes_at (b+32) (LENGTH bs) t.vs_memory = bs /\
   (!i. b+32 <= i /\ i < b+32+LENGTH bs ==> i NOTIN tn'.t_mem)` by
    (qpat_x_assum `expr_val_at _ _ _ _ _ _ _ _ _` mp_tac >>
     simp[expr_val_at_def, is_word_type_def, val_footprint_def,
          wordsTheory.w2n_n2w] >> strip_tac
     >- (rename1 `FLOOKUP s.vs_allocas aid = SOME (off,sz)` >>
         `aid < sk.cs_next_id` by decide_tac >>
         conj_tac
         >- (`mem_bytes_at off sz t.vs_memory = mem_bytes_at off sz s.vs_memory` by
               (fs[wb_frame_def] >> metis_tac[]) >>
             drule (cj 1 valueEncodingProofsTheory.mem_bytes_at_agree_window) >>
             disch_then (qspecl_then [`b+32`, `LENGTH bs`] mp_tac) >>
             (impl_tac >- decide_tac) >> simp[]) >>
         rpt strip_tac >>
         `off <= i /\ i < off+sz` by decide_tac >>
         fs[ghost_kept_at_def] >> metis_tac[]) >>
     rename1 `local_region cenv es.scopes s name off sz` >>
     reverse conj_tac
     >- (rpt strip_tac >> `off <= i /\ i < off+sz` by decide_tac >>
         fs[ghost_kept_at_def] >> metis_tac[]) >>
     (* Both exact locals and widened bytestring locals avoid the length words. *)
     `!k. dynarray_len_untupled cenv name k ==>
          b+32+LENGTH bs <= off+k \/ off+k+32 <= b+32` by
       (rpt strip_tac >> drule dynarray_len_untupled_imp_at >> strip_tac >>
        qpat_x_assum `local_val_at _ _ _ _ _ _` mp_tac >>
        simp[local_val_at_def] >> strip_tac
        >- (`dynarray_free (BaseTV (BytesT (Dynamic cap)))` by simp[dynarray_free_base] >>
            drule_all localPathLengthSeparationModsTheory.local_path_at_dynarray_apart_mods >>
            drule val_footprint_le >> simp[val_footprint_def] >> decide_tac) >>
        `dynarray_free (BaseTV bt0)` by simp[dynarray_free_base] >>
        drule_all localPathLengthSeparationModsTheory.local_path_at_dynarray_apart_mods >>
        fs[val_footprint_def] >> decide_tac) >>
     fs[wb_frame_def, locals_kept_def] >>
     qpat_x_assum `!n b sz off len. _ ==> _` drule >>
     disch_then (qspecl_then [`b+32`, `LENGTH bs`] mp_tac) >>
     simp[] >> (impl_tac >- (rpt strip_tac >>
       qpat_assum `!k. dynarray_len_untupled cenv name k ==> _` drule >> decide_tac)) >>
     simp[]) >>
  gen_tac >> strip_tac >>
  `mem_bytes_at (b+32) (LENGTH bs) t.vs_memory =
   mem_bytes_at (b+32) (LENGTH bs) mem` suffices_by simp[] >>
  irule mem_bytes_at_bytewise >> fs[mem_agree_outside_def] >> metis_tac[]
QED
