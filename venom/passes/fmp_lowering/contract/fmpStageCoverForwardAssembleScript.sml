(* Forwarding assembly, conditional only on source-operand prefix transport. *)
Theory fmpStageCoverForwardAssemble
Ancestors
  fmpStageCoverForwardInterval fmpStageRel contextCodegenRel
  contextCodegenRelProps lowerDloadPtrForward fmpStepSupply
  livenessTransferProofs o1PassContract venomExecSemantics venomExecProofs
  venomInst irSupply rich_list list

Theorem fmp_cover_interval_slice[local]:
  p < j /\
  (!h. h <= j-p ==> get_instruction tb (tp+h) = get_instruction bb (p+h)) /\
  get_instruction bb j = SOME last ==>
  TAKE (tp+(j-p)-SUC tp) (DROP (SUC tp) tb.bb_instructions) =
  TAKE (j-SUC p) (DROP (SUC p) bb.bb_instructions)
Proof
  strip_tac >>
  `j < LENGTH bb.bb_instructions` by gvs[get_instruction_def, AllCaseEqs()] >>
  `get_instruction tb (tp+(j-p)) = SOME last` by
    (first_x_assum (qspec_then `j-p` mp_tac) >> simp[]) >>
  `tp+(j-p) < LENGTH tb.bb_instructions` by
    gvs[get_instruction_def, AllCaseEqs()] >>
  irule LIST_EQ >> simp[LENGTH_TAKE, LENGTH_DROP] >>
  rpt strip_tac >>
  `x < j-SUC p /\ SUC x <= j-p /\
   x + SUC p < LENGTH bb.bb_instructions /\
   x + SUC tp < LENGTH tb.bb_instructions` by decide_tac >>
  simp[EL_TAKE, EL_DROP] >>
  first_x_assum (qspec_then `SUC x` mp_tac) >>
  simp[get_instruction_def, arithmeticTheory.ADD_CLAUSES,
       arithmeticTheory.ADD_COMM]
QED

Theorem fmp_cover_block_operand:
  lookup_block lbl fn.fn_blocks = SOME bb /\ MEM q bb.bb_instructions /\
  MEM (Var v) q.inst_operands ==> MEM v (fn_ir_vars fn)
Proof
  strip_tac >> simp[fn_ir_vars_member] >>
  qexistsl_tac [`bb`,`q`] >> simp[] >>
  drule lookup_block_mem >> strip_tac >> simp[] >>
  simp[inst_uses_def, MEM_operand_vars_eq_Var]
QED

Theorem fmp_cover_forward_fetch_pair:
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j /\
  (!h. h <= j-p ==> get_instruction bb' (tp+h) = get_instruction bb (p+h)) /\
  (!a b.
    (!v. a = Var v ==> MEM v (fn_ir_vars fn)) /\
    (!v. b = Var v ==> MEM v (fn_ir_vars fn)) /\
    same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
    same_after_assigns (REVERSE (TAKE tp bb'.bb_instructions)) a b) ==>
  revert_forward_pair bb' tp (tp+(j-p))
Proof
  strip_tac >> pop_assum (mk_asm "prefix") >>
  `p < j` by metis_tac[revert_forward_pair_def] >>
  `tp < tp+(j-p)` by decide_tac >>
  qpat_x_assum `revert_forward_pair bb p j` mp_tac >>
  rewrite_tac[revert_forward_pair_def] >> strip_tac >>
  rename [`inst1.inst_operands = [pr; src; rds]`,
          `inst2.inst_operands = [pv; rdv]`] >>
  `get_instruction bb' tp = SOME inst1 /\
   get_instruction bb' (tp+(j-p)) = SOME inst2` by
    (conj_tac >-
       (qpat_assum `!h. h <= j-p ==> get_instruction bb' _ = _`
          (qspec_then `0` assume_tac) >> fs[] >> metis_tac[]) >>
     qpat_assum `!h. h <= j-p ==> get_instruction bb' _ = _`
       (qspec_then `j-p` mp_tac) >> simp[]) >>
  `TAKE (tp+(j-p)-SUC tp) (DROP (SUC tp) bb'.bb_instructions) =
   TAKE (j-SUC p) (DROP (SUC p) bb.bb_instructions)` by
    (irule fmp_cover_interval_slice >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac
  >- (rpt strip_tac >>
      `p < p+(k-tp) /\ p+(k-tp) < j /\ k-tp <= j-p /\ tp+(k-tp) = k` by decide_tac >>
      `get_instruction bb (p+(k-tp)) = SOME inst` by metis_tac[] >>
      metis_tac[]) >>
  (* All operands used in the three prefix comparisons are source operands,
     including those reached by walking the unchanged middle ASSIGNs. *)
  `MEM inst1 bb.bb_instructions /\ MEM inst2 bb.bb_instructions` by
    (qpat_assum `get_instruction bb p = SOME inst1` mp_tac >>
     qpat_assum `get_instruction bb j = SOME inst2` mp_tac >>
     simp[NoAsms, get_instruction_def, AllCaseEqs()] >> rpt strip_tac >>
     gvs[] >> simp[EL_MEM]) >>
  `!v. MEM (Var v) (inst1.inst_operands ++ inst2.inst_operands) ==>
       MEM v (fn_ir_vars fn)` by
    (simp[NoAsms, MEM_APPEND] >> rpt strip_tac >>
     irule fmp_cover_block_operand >> metis_tac[]) >>
  `!op v. MEM op [pr; src; rds; pv; rdv] /\ op = Var v ==>
      MEM v (fn_ir_vars fn)` by
    (rpt gen_tac >> strip_tac >>
     first_x_assum (qspec_then `v` irule) >>
     qpat_x_assum `MEM op _` mp_tac >>
     qpat_assum `op = Var v` SUBST1_TAC >> simp[] >> metis_tac[]) >>
  qmatch_asmsub_abbrev_tac `same_after_assigns _ pr (resolve_block_assigns mid pv)` >>
  `!q v. MEM q mid /\ MEM (Var v) q.inst_operands ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> irule fmp_cover_block_operand >>
     qexistsl [`bb`, `lbl`, `q`] >> simp[] >>
     qpat_x_assum `MEM q mid` mp_tac >> simp[Abbr `mid`] >>
     strip_tac >> drule MEM_TAKE >> strip_tac >>
     drule rich_listTheory.MEM_DROP_IMP >> simp[]) >>
  `!op v. (!v. op = Var v ==> MEM v (fn_ir_vars fn)) /\
     resolve_block_assigns mid op = Var v ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> irule resolve_block_assigns_tracked >>
     qexistsl [`op`, `mid`] >> simp[] >> metis_tac[]) >>
  qexistsl [`inst1`,`inst2`,`pr`,`src`,`rds`,`pv`,`rdv`] >>
  qpat_assum `TAKE _ (DROP _ bb'.bb_instructions) = _`
    (fn th => pure_rewrite_tac[th]) >>
  qpat_assum `Abbrev (mid = _)`
    (fn th => pure_rewrite_tac[GSYM (REWRITE_RULE[markerTheory.Abbrev_def] th)]) >>
  pure_asm_rewrite_tac[] >> simp[NoAsms] >>
  rpt conj_tac >> asm "prefix" irule >> simp[] >> metis_tac[MEM]
QED

Theorem fmp_cover_forward_from_lowered_prefix:
  (!lbl bb bb' p tp inst a b.
    lookup_block lbl fn.fn_blocks = SOME bb /\
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    get_instruction bb p = SOME inst /\ inst.inst_opcode = RETURNDATACOPY /\
    get_instruction bb' tp = SOME inst /\
    (!v. a = Var v ==> MEM v (fn_ir_vars fn)) /\
    (!v. b = Var v ==> MEM v (fn_ir_vars fn)) /\
    same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
    same_after_assigns (REVERSE (TAKE tp bb'.bb_instructions)) a b) ==>
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    revert_forward_pair bb'
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions p)
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions j)
Proof
  strip_tac >> pop_assum (mk_asm "transport") >> strip_tac >>
  `p < j` by metis_tac[revert_forward_pair_def] >>
  qabbrev_tac `pos = \k. fmp_stage_tidx (fmp_stage_plan infos ctx fn)
    (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions k` >>
  (* Relate the physical fetch index to the per-block control map. *)
  `!k. p <= k /\ k <= j ==>
    pos k = (if fn_is_context_entry ctx fn /\ IS_SOME (fmp_stage_root infos ctx fn)
             then fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions k +
                    (case fmp_entry_root_blocks infos (strip_dalloca_restores fn) of
                       SOME labels => if MEM lbl labels then 1 else 0 | NONE => 0)
             else fmp_stage_tidx (fmp_stage_plan infos ctx fn)
                    (fmp_stage_root infos ctx fn) lbl bb.bb_instructions k)` by
    (gen_tac >> strip_tac >>
     reverse (Cases_on `fn_is_context_entry ctx fn`)
     >- (Cases_on `fmp_stage_root infos ctx fn`
         >- simp[Abbr `pos`, fmp_stage_root_at_def, fmp_stage_roots_def] >>
         rename1 `fmp_stage_root infos ctx fn = SOME r` >> PairCases_on `r` >>
         Cases_on `lbl = r0` >>
         simp[Abbr `pos`, fmp_stage_root_at_def, fmp_stage_roots_def,
              alistTheory.ALOOKUP_def, fmp_stage_tidx_def]) >>
     Cases_on `fmp_stage_root infos ctx fn`
     >- simp[Abbr `pos`, fmp_stage_root_at_def, fmp_stage_roots_def] >>
     `fn.fn_fmp_signature = NONE /\
      (?info. FLOOKUP infos fn.fn_name = SOME info /\ info.fi_needs_fmp) /\
      (?users pc tail. split_fmp_entry fn = SOME (FmpEntryLayout users pc tail))` by
       (qpat_assum `fmp_stage_root _ _ _ = SOME _` mp_tac >>
        pure_once_rewrite_tac[fmp_stage_root_def] >>
        Cases_on `FLOOKUP infos fn.fn_name` >>
        simp[AllCaseEqs(), pairTheory.EXISTS_PROD] >>
        metis_tac[]) >>
     simp[Abbr `pos`] >>
     drule_all fmpStageControlTheory.fmp_control_source_root >>
     disch_then (fn th => pure_once_rewrite_tac[th]) >>
     Cases_on `fmp_entry_root_blocks infos (strip_dalloca_restores fn)` >>
     simp[fmp_stage_tidx_def] >>
     rename1 `fmp_entry_root_blocks infos (strip_dalloca_restores fn) = SOME labels` >>
     Cases_on `MEM lbl labels` >> simp[] >>
     drule_all fmp_cover_interval_opcode >> strip_tac >>
     `~is_param_opcode (EL k bb.bb_instructions).inst_opcode /\
      (EL k bb.bb_instructions).inst_opcode <> PHI` by
       (qpat_x_assum `MEM _ [RETURNDATACOPY; ASSIGN; REVERT]` mp_tac >>
        Cases_on `(EL k bb.bb_instructions).inst_opcode` >> simp[NoAsms, is_param_opcode_def]) >>
     Cases_on `fn_entry_label fn = SOME lbl` >> simp[]
     >- (drule_all fmpStageControlTheory.fmp_control_entry_prefix >> strip_tac >>
         IF_CASES_TAC >> simp[] >>
         `k < LENGTH prefix` by
           (qpat_assum `~(LENGTH (FILTER _ _) <= k)` mp_tac >>
            qpat_assum `FILTER _ _ = prefix` (fn th => pure_rewrite_tac[th]) >> decide_tac) >>
         `EL k bb.bb_instructions = EL k prefix` by simp[EL_APPEND1] >>
         qpat_assum `EVERY _ prefix` (qspec_then `k` mp_tac o REWRITE_RULE [EVERY_EL]) >>
         qpat_assum `EL k bb.bb_instructions = EL k prefix`
           (fn th => pure_once_rewrite_tac[GSYM th]) >> simp[]) >>
     IF_CASES_TAC >> simp[] >>
     `k < phi_prefix_length bb.bb_instructions` by decide_tac >>
     metis_tac[phi_prefix_length_el_phi]) >>
  (* Every instruction in the interval contributes exactly one slot. *)
  `!d. d <= j-p ==> pos (p+d) = pos p + d` by
    (gen_tac >> strip_tac >>
     `p <= p+d /\ p+d <= j /\ p <= p /\ p <= j` by decide_tac >>
     simp[] >>
     reverse (Cases_on `fn_is_context_entry ctx fn`) >> simp[]
     >- metis_tac[fmp_cover_interval_tidx, arithmeticTheory.ADD_COMM] >>
     `!h. h <= j-p ==>
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (p+h) =
       fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions p + h` by
       (Induct >> simp[] >> strip_tac >>
        `p <= h+p /\ h+p <= j /\ h <= j-p` by decide_tac >>
        `~((lbl,h+p) IN FDOM (fmp_stage_plan infos ctx fn)) /\
           (EL (h+p) bb.bb_instructions).inst_opcode <> DALLOCA /\
           (EL (h+p) bb.bb_instructions).inst_opcode <> SETFMP` by
          (conj_tac >- metis_tac[fmp_cover_interval_point] >>
           drule_all fmp_cover_interval_opcode >> strip_tac >> gvs[]) >>
        `fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (SUC (h+p)) =
          SUC (fmp_stage_tidx (fmp_stage_plan infos ctx fn) NONE lbl bb.bb_instructions (h+p))` by
          (irule fmpStageControlTheory.fmp_stage_tidx_suc >> simp[]) >>
        fs[arithmeticTheory.ADD_CLAUSES]) >>
     qpat_x_assum `!h. h <= j-p ==> fmp_stage_tidx _ NONE _ _ _ = _`
       (qspec_then `d` mp_tac) >>
     Cases_on `fmp_stage_root infos ctx fn` >> simp[]) >>
  `!k. p <= k /\ k <= j ==>
     ?b. lookup_block lbl fn'.fn_blocks = SOME b /\
         get_instruction b (pos k) = get_instruction bb k` by
    (gen_tac >> strip_tac >>
     drule_all fmp_cover_interval_opcode >> strip_tac >>
     mp_tac (Q.INST [`idx` |-> `k`] fmp_cover_interval_fetch) >>
     simp[get_instruction_def] >> metis_tac[]) >>
  `?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
         get_instruction bb' (pos p) = get_instruction bb p` by
    (first_x_assum irule >> decide_tac) >>
  `!h. h <= j-p ==> get_instruction bb' (pos p+h) = get_instruction bb (p+h)` by
    (gen_tac >> strip_tac >>
     `p <= p+h /\ p+h <= j` by decide_tac >>
     `pos (p+h) = pos p+h` by simp[] >>
     `?b. lookup_block lbl fn'.fn_blocks = SOME b /\
          get_instruction b (pos (p+h)) = get_instruction bb (p+h)` by simp[] >>
     metis_tac[optionTheory.SOME_11]) >>
  `pos j = pos p+(j-p)` by
    (`p+(j-p) = j` by decide_tac >> metis_tac[arithmeticTheory.LESS_EQ_REFL]) >>
  qexists_tac `bb'` >> conj_tac >- first_assum ACCEPT_TAC >>
  `revert_forward_pair bb' (pos p) (pos j)` suffices_by simp[NoAsms, Abbr `pos`] >>
  qpat_x_assum `pos j = _` (fn th => pure_rewrite_tac[th]) >>
  qabbrev_tac `tp = pos p` >>
  mp_tac (Q.INST [`tp` |-> `tp`, `bb'` |-> `bb'`, `p` |-> `p`, `j` |-> `j`,
    `fn` |-> `fn`, `lbl` |-> `lbl`, `bb` |-> `bb`] fmp_cover_forward_fetch_pair) >>
  (impl_tac >- (
    `!h. h <= j-p ==> get_instruction bb' (tp+h) = get_instruction bb (p+h)` by
      (simp[Abbr `tp`] >> metis_tac[]) >>
    `get_instruction bb' tp = get_instruction bb p` by fs[Abbr `tp`] >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >>
    conj_tac >- first_assum ACCEPT_TAC >> rpt strip_tac >>
    asm "transport" irule >>
    qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` (irule_at Any) >>
    qpat_assum `revert_forward_pair bb p j`
      (strip_assume_tac o REWRITE_RULE [revert_forward_pair_def]) >>
    qexistsl_tac [`p`, `inst1`] >> simp[])) >>
  simp[]
QED

Theorem fmp_cover_forward_from_prefix:
  (!rpolicy D C C' vs vs' fmp eom fn fn' lbl bb bb' p tp inst a b.
    fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\
    MEM fn C.ctx_functions /\
    lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
    lookup_block lbl fn.fn_blocks = SOME bb /\
    lookup_block lbl fn'.fn_blocks = SOME bb' /\
    get_instruction bb p = SOME inst /\ inst.inst_opcode = RETURNDATACOPY /\
    get_instruction bb' tp = SOME inst /\
    (!v. a = Var v ==> MEM v (fn_ir_vars fn)) /\
    (!v. b = Var v ==> MEM v (fn_ir_vars fn)) /\
    same_after_assigns (REVERSE (TAKE p bb.bb_instructions)) a b ==>
    same_after_assigns (REVERSE (TAKE tp bb'.bb_instructions)) a b) ==>
  !rpolicy D C C' vs vs' fmp eom fn fn' infos ctx runner lbl bb p j.
  fmp_stage_ctx rpolicy D C C' vs vs' fmp eom /\ MEM fn C.ctx_functions /\
  lookup_function fn.fn_name C'.ctx_functions = SOME fn' /\
  fmp_stage_lowered infos ctx runner fn fn' /\
  lookup_block lbl fn.fn_blocks = SOME bb /\ revert_forward_pair bb p j ==>
  ?bb'. lookup_block lbl fn'.fn_blocks = SOME bb' /\
    revert_forward_pair bb'
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions p)
      (fmp_stage_tidx (fmp_stage_plan infos ctx fn)
         (fmp_stage_root_at infos ctx fn lbl) lbl bb.bb_instructions j)
Proof
  DISCH_THEN (mk_asm "transport") >> rpt gen_tac >> strip_tac >>
  irule fmp_cover_forward_from_lowered_prefix >> simp[] >> conj_tac
  >- (rpt strip_tac >>
      asm "transport" (qspecl_then
        [`rpolicy`, `D`, `C`, `C'`, `vs`, `vs'`, `fmp`, `eom`, `fn`, `fn'`] mp_tac) >>
      metis_tac[]) >>
  qexists_tac `runner` >> simp[]
QED

(*
Resume fmp_cover_forward_from_prefix[middle]:
  rpt strip_tac >>
  `p < p+(k-tp) /\ p+(k-tp) < j /\ k-tp <= j-p /\
   tp+(k-tp) = k` by decide_tac >>
  `get_instruction bb (p+(k-tp)) = SOME inst` by metis_tac[] >>
  metis_tac[]
QED
*)

(*
Resume fmp_cover_forward_from_prefix[operands]:
  `MEM inst1 bb.bb_instructions /\ MEM inst2 bb.bb_instructions` by
    (qpat_assum `get_instruction bb p = SOME inst1` mp_tac >>
     qpat_assum `get_instruction bb j = SOME inst2` mp_tac >>
     rpt (pop_assum kall_tac) >>
     simp[get_instruction_def, AllCaseEqs()] >> rpt strip_tac >>
     gvs[] >> simp[MEM_EL] >> metis_tac[]) >>
  `!op v. MEM op [pr; src; rds; pv; rdv] /\ op = Var v ==>
      MEM v (fn_ir_vars fn)` by
    (qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` mp_tac >>
     qpat_assum `MEM inst1 bb.bb_instructions` mp_tac >>
     qpat_assum `MEM inst2 bb.bb_instructions` mp_tac >>
     qpat_assum `inst1.inst_operands = _` mp_tac >>
     qpat_assum `inst2.inst_operands = _` mp_tac >>
     rpt (pop_assum kall_tac) >> rpt strip_tac >>
     fs[] >> metis_tac[fmp_cover_block_operand, MEM]) >>
  qmatch_asmsub_abbrev_tac `same_after_assigns _ pr (resolve_block_assigns mid pv)` >>
  `!q v. MEM q mid /\ MEM (Var v) q.inst_operands ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> irule fmp_cover_block_operand >>
     qexistsl_tac [`bb`,`lbl`,`q`] >> simp[] >>
     qpat_x_assum `MEM q mid` mp_tac >> simp[Abbr `mid`] >>
     strip_tac >> drule MEM_TAKE >> strip_tac >>
     drule rich_listTheory.MEM_DROP_IMP >> simp[]) >>
  `!op v. (!v. op = Var v ==> MEM v (fn_ir_vars fn)) /\
     resolve_block_assigns mid op = Var v ==> MEM v (fn_ir_vars fn)` by
    (rpt strip_tac >> irule resolve_block_assigns_tracked >>
     qexistsl_tac [`op`,`mid`] >> simp[] >> metis_tac[]) >>
  qexistsl_tac [`inst2`,`pv`,`rdv`] >>
  `j+tp-p = tp+(j-p) /\ j+tp-(p+SUC tp) = tp+(j-p)-SUC tp` by decide_tac >>
  qpat_x_assum `j+tp-p = _` (fn th => rewrite_tac[th]) >>
  qpat_x_assum `j+tp-(p+SUC tp) = _` (fn th => rewrite_tac[th]) >>
  qpat_assum `TAKE _ (DROP _ bb'.bb_instructions) = _`
    (fn th => rewrite_tac[th]) >>
  qpat_x_assum `Abbrev (mid = _)` (assume_tac o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  pure_asm_rewrite_tac[] >> simp[NoAsms] >>
  rpt conj_tac >> asm "prefix" irule >>
  qpat_assum `fmp_stage_ctx rpolicy D C C' vs vs' fmp eom` (irule_at Any) >>
  qpat_assum `lookup_block lbl fn.fn_blocks = SOME bb` (irule_at Any) >>
  qpat_assum `get_instruction bb p = SOME inst1` (irule_at Any) >>
  qpat_assum `lookup_function fn.fn_name C'.ctx_functions = SOME fn'` (irule_at Any) >>
  simp[] >> metis_tac[MEM]
QED
*)

(* Finalise fmp_cover_forward_from_prefix *)
