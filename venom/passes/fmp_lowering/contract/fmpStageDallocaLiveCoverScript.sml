Theory fmpStageDallocaLiveCover
Ancestors
  fmpStageRel lowerDloadPtrDalloca ptrDiscipline venomState
  finite_map list words arithmetic

Theorem fmp_dalloca_step_prov_eq:
  inst.inst_opcode = DALLOCA /\ inst.inst_outputs = [out] /\
  step_inst k C inst s = OK s1 /\
  w2n s1.vs_fmp = w2n s.vs_fmp + z ==>
  step_prov PG G inst s1 = G |+ (out,(w2n s.vs_fmp,z))
Proof
  strip_tac >>
  `lookup_var out s1 = SOME s.vs_fmp` by
    (qpat_x_assum `step_inst _ _ _ _ = OK _` mp_tac >>
     simp[dalloca_step_success] >> strip_tac >>
     gvs[lookup_var_def, update_var_def, FLOOKUP_UPDATE]) >>
  simp[step_prov_def, out_prov_def, set_prov_def]
QED

(* Only surviving live variables need a bound at the old raw frontier. *)
Theorem fmp_dalloca_live_cover:
  fmp_frame_covers sm env eb lo (DRESTRICT G (set live0)) /\
  (!v b n. MEM v live0 /\ FLOOKUP G v = SOME (b,n) /\ 0 < n ==>
     b+n <= raw) /\
  (!b n c id. FLOOKUP sm (b,n) = SOME (c,id) ==>
     0 < n /\ c+n <= lo) /\
  (!v. MEM v live1 /\ v <> out ==> MEM v live0) /\
  MEM site (fmp_bases env out) ==>
  fmp_frame_covers
    (if z = 0 then sm else sm |+ ((raw,z),(lo,site))) env eb (lo+z)
    (DRESTRICT (G |+ (out,(raw,z))) (set live1))
Proof
  strip_tac >> simp[fmp_frame_covers_def, FLOOKUP_DRESTRICT] >>
  map_every qx_gen_tac [`v`, `b`, `n`, `c`, `id`] >>
  Cases_on `MEM v live1` >> simp[] >>
  Cases_on `v = out` >> simp[FLOOKUP_UPDATE] >> strip_tac
  >- (Cases_on `z = 0` >> gvs[FLOOKUP_UPDATE] >>
      qpat_x_assum `!b n c id. _` drule >> simp[]) >>
  `MEM v live0` by metis_tac[] >>
  `FLOOKUP sm (b,n) = SOME (c,id)` by
    (Cases_on `z = 0` >- gvs[] >>
     Cases_on `(raw,z) = (b,n)`
     >- (qpat_x_assum `!v b n. _ ==> _ <= _`
           (qspecl_then [`v`, `b`, `n`] mp_tac) >>
         gvs[] >> decide_tac) >>
     gvs[FLOOKUP_UPDATE]) >>
  `c < lo` by
    (qpat_x_assum `!b n c id. _` drule >> decide_tac) >>
  `FLOOKUP (DRESTRICT G (set live0)) v = SOME (b,n)` by
    simp[FLOOKUP_DRESTRICT] >>
  fs[fmp_frame_covers_def] >>
  qpat_x_assum `!v b z c id. _` drule_all >> simp[]
QED
