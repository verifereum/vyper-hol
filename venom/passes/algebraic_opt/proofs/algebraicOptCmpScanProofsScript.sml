Theory algebraicOptCmpScanProofs
Ancestors
  algebraicOptDefs dfgDefs venomInst list passSimulationDefs dfgAnalysisProps
  venomWf venomFnInstsProofs finite_map

Definition ao_cmp_source_def:
  ao_cmp_source dfg inst op w v after <=>
    is_comparator inst.inst_opcode /\
    inst.inst_operands = [op; Lit w] /\ inst.inst_outputs = [v] /\
    dfg_get_uses dfg v = [after] /\
    (after.inst_opcode = ISZERO \/ after.inst_opcode = ASSERT) /\
    (?lo never hi.
      (if inst.inst_opcode = SGT \/ inst.inst_opcode = SLT
       then ao_signed_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
       else ao_unsigned_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT))
        = (lo,never,hi) /\ w <> never)
End

Definition ao_cmp_flip_cert_def:
  ao_cmp_flip_cert dfg inst action <=>
    ?op w v after. ao_cmp_source dfg inst op w v after /\
      action = (inst.inst_id, flip_comparison_opcode inst.inst_opcode,
        (if inst.inst_opcode = GT \/ inst.inst_opcode = SGT
         then w + 1w else w - 1w), op)
End

Definition ao_cmp_remove_cert_def:
  ao_cmp_remove_cert dfg inst id <=>
    ?op w v after iz_out. ao_cmp_source dfg inst op w v after /\
      after.inst_opcode = ISZERO /\ after.inst_id = id /\
      after.inst_outputs = [iz_out] /\
      LENGTH (dfg_get_uses dfg iz_out) = 1 /\
      (HD (dfg_get_uses dfg iz_out)).inst_opcode <> ASSERT
End

Definition ao_cmp_insert_cert_def:
  ao_cmp_insert_cert dfg inst action <=>
    ?op w v after. ao_cmp_source dfg inst op w v after /\
      after.inst_opcode = ASSERT /\
      action = (after.inst_id, v, inst.inst_id)
End

Theorem ao_cmp_flip_cert_intro:
  ao_cmp_source dfg inst op w v after ==>
  ao_cmp_flip_cert dfg inst
    (inst.inst_id, flip_comparison_opcode inst.inst_opcode,
     (if inst.inst_opcode = GT \/ inst.inst_opcode = SGT
      then w + 1w else w - 1w), op)
Proof
  simp[ao_cmp_flip_cert_def] >> metis_tac[]
QED

Theorem ao_cmp_remove_cert_intro:
  ao_cmp_source dfg inst op w v after /\
  after.inst_opcode = ISZERO /\ after.inst_outputs = [iz] /\
  LENGTH (dfg_get_uses dfg iz) = 1 /\
  (HD (dfg_get_uses dfg iz)).inst_opcode <> ASSERT ==>
  ao_cmp_remove_cert dfg inst after.inst_id
Proof
  simp[ao_cmp_remove_cert_def] >> metis_tac[]
QED

Theorem ao_cmp_insert_cert_intro:
  ao_cmp_source dfg inst op w v after /\ after.inst_opcode = ASSERT ==>
  ao_cmp_insert_cert dfg inst (after.inst_id, v, inst.inst_id)
Proof
  simp[ao_cmp_insert_cert_def] >> metis_tac[]
QED

Theorem ao_cmp_flip_cert_origin:
  ao_cmp_flip_cert dfg inst (id,opc,w',op) ==>
  ?w v after lo never hi.
    inst.inst_id = id /\ is_comparator inst.inst_opcode /\
    inst.inst_operands = [op; Lit w] /\ inst.inst_outputs = [v] /\
    dfg_get_uses dfg v = [after] /\
    (after.inst_opcode = ISZERO \/ after.inst_opcode = ASSERT) /\
    opc = flip_comparison_opcode inst.inst_opcode /\
    w' = (if inst.inst_opcode = GT \/ inst.inst_opcode = SGT
          then w + 1w else w - 1w) /\
    (if inst.inst_opcode = SGT \/ inst.inst_opcode = SLT
     then ao_signed_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
     else ao_unsigned_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT))
      = (lo,never,hi) /\ w <> never
Proof
  simp[ao_cmp_flip_cert_def, ao_cmp_source_def] >>
  strip_tac >> gvs[] >> metis_tac[]
QED

Definition ao_cmp_origins_def:
  ao_cmp_origins dfg xs fs rs ins <=>
    EVERY (\a. ?i. MEM i xs /\ ao_cmp_flip_cert dfg i a) fs /\
    EVERY (\a. ?i. MEM i xs /\ ao_cmp_remove_cert dfg i a) rs /\
    EVERY (\a. ?i. MEM i xs /\ ao_cmp_insert_cert dfg i a) ins
End

Theorem ao_cmp_origins_empty:
  ao_cmp_origins dfg [] [] [] []
Proof
  simp[ao_cmp_origins_def]
QED

Theorem ao_cmp_origins_extend:
  ao_cmp_origins dfg xs fs rs ins ==>
  ao_cmp_origins dfg (h::xs) fs rs ins
Proof
  simp[ao_cmp_origins_def, EVERY_MEM] >> metis_tac[]
QED

Theorem ao_cmp_origins_remove:
  ao_cmp_origins dfg xs fs rs ins /\
  ao_cmp_flip_cert dfg h f /\ ao_cmp_remove_cert dfg h r ==>
  ao_cmp_origins dfg (h::xs) (f::fs) (r::rs) ins
Proof
  strip_tac >> drule ao_cmp_origins_extend >>
  disch_then (qspec_then `h` mp_tac) >>
  simp[ao_cmp_origins_def] >> metis_tac[]
QED

Theorem ao_cmp_origins_insert:
  ao_cmp_origins dfg xs fs rs ins /\
  ao_cmp_flip_cert dfg h f /\ ao_cmp_insert_cert dfg h a ==>
  ao_cmp_origins dfg (h::xs) (f::fs) rs (a::ins)
Proof
  strip_tac >> drule ao_cmp_origins_extend >>
  disch_then (qspec_then `h` mp_tac) >>
  simp[ao_cmp_origins_def] >> metis_tac[]
QED

Theorem ao_cmp_origins_head:
  ao_cmp_flip_scan dfg xs = (fs,rs,ins) /\
  ao_cmp_origins dfg xs fs rs ins /\
  ao_cmp_flip_scan dfg (h::xs) = (fs',rs',ins') ==>
  ao_cmp_origins dfg (h::xs) fs' rs' ins'
Proof
  strip_tac >>
  drule ao_cmp_origins_extend >>
  disch_then (qspec_then `h` assume_tac) >>
  qpat_x_assum `ao_cmp_flip_scan dfg (h::xs) = _` mp_tac >>
  simp[Once ao_cmp_flip_scan_def] >> disch_tac >>
  Cases_on `is_comparator h.inst_opcode` >> gvs[] >>
  Cases_on `h.inst_operands` >> gvs[] >>
  rename1 `h.inst_operands = op::ops` >>
  Cases_on `ops` >> gvs[] >>
  rename1 `h.inst_operands = op::arg::ops` >>
  Cases_on `ops` >> gvs[] >>
  Cases_on `arg` >> gvs[] >>
  Cases_on `h.inst_outputs` >> gvs[] >>
  rename1 `h.inst_outputs = v::outs` >>
  Cases_on `outs` >> gvs[] >>
  Cases_on `LENGTH (dfg_get_uses dfg v) = 1` >> gvs[] >>
  Cases_on `(HD (dfg_get_uses dfg v)).inst_opcode = ISZERO \/
            (HD (dfg_get_uses dfg v)).inst_opcode = ASSERT`
  >- (pairarg_tac >> gvs[] >>
      Cases_on `c = never` >> gvs[] >>
      `dfg_get_uses dfg v = [HD (dfg_get_uses dfg v)]` by
        (Cases_on `dfg_get_uses dfg v` >> gvs[] >>
         rename1 `LENGTH tail = 0` >> Cases_on `tail` >> gvs[]) >>
      `ao_cmp_source dfg h op c v (HD (dfg_get_uses dfg v))` by
        (simp[ao_cmp_source_def] >> metis_tac[]) >>
      Cases_on `(HD (dfg_get_uses dfg v)).inst_opcode = ISZERO` >> gvs[]
      >- (Cases_on `(HD (dfg_get_uses dfg v)).inst_outputs` >> gvs[] >>
          rename1 `(HD (dfg_get_uses dfg v)).inst_outputs = iz::outs` >>
          Cases_on `outs` >> gvs[] >>
          Cases_on `LENGTH (dfg_get_uses dfg iz) = 1` >> gvs[] >>
          Cases_on `(HD (dfg_get_uses dfg iz)).inst_opcode = ASSERT` >> gvs[] >>
          irule ao_cmp_origins_remove >>
          metis_tac[ao_cmp_flip_cert_intro, ao_cmp_remove_cert_intro]) >>
      irule ao_cmp_origins_insert >>
      metis_tac[ao_cmp_flip_cert_intro, ao_cmp_insert_cert_intro]) >>
  gvs[]
QED

Theorem ao_cmp_flip_scan_origins:
  !xs dfg fs rs ins.
    ao_cmp_flip_scan dfg xs = (fs,rs,ins) ==>
    ao_cmp_origins dfg xs fs rs ins
Proof
  Induct >> rpt gen_tac
  >- simp[ao_cmp_flip_scan_def, ao_cmp_origins_empty] >>
  Cases_on `ao_cmp_flip_scan dfg xs` >>
  rename1 `ao_cmp_flip_scan dfg xs = (fs0, rest)` >>
  Cases_on `rest` >> strip_tac >>
  irule ao_cmp_origins_head >> metis_tac[]
QED

Theorem ao_cmp_flip_scan_flip_origin:
  !dfg xs flips removes inserts id opc w' op.
    ao_cmp_flip_scan dfg xs = (flips, removes, inserts) /\
    MEM (id,opc,w',op) flips ==>
    ?inst w v after lo never hi.
      MEM inst xs /\ inst.inst_id = id /\
      is_comparator inst.inst_opcode /\
      inst.inst_operands = [op; Lit w] /\ inst.inst_outputs = [v] /\
      dfg_get_uses dfg v = [after] /\
      (after.inst_opcode = ISZERO \/ after.inst_opcode = ASSERT) /\
      opc = flip_comparison_opcode inst.inst_opcode /\
      w' = (if inst.inst_opcode = GT \/ inst.inst_opcode = SGT
            then w + 1w else w - 1w) /\
      (if inst.inst_opcode = SGT \/ inst.inst_opcode = SLT
       then ao_signed_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
       else ao_unsigned_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT))
        = (lo,never,hi) /\ w <> never
Proof
  rpt strip_tac >> drule ao_cmp_flip_scan_origins >>
  simp[ao_cmp_origins_def, EVERY_MEM] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  drule ao_cmp_flip_cert_origin >> strip_tac >>
  qexists_tac `i` >> gvs[] >> metis_tac[]
QED

Theorem ao_cmp_flip_scan_remove_origin:
  !dfg xs flips removes inserts id.
    ao_cmp_flip_scan dfg xs = (flips,removes,inserts) /\ MEM id removes ==>
    ?inst op w v after iz_out lo never hi.
      MEM inst xs /\ is_comparator inst.inst_opcode /\
      inst.inst_operands = [op; Lit w] /\ inst.inst_outputs = [v] /\
      dfg_get_uses dfg v = [after] /\
      after.inst_opcode = ISZERO /\ after.inst_id = id /\
      after.inst_outputs = [iz_out] /\
      LENGTH (dfg_get_uses dfg iz_out) = 1 /\
      (HD (dfg_get_uses dfg iz_out)).inst_opcode <> ASSERT /\
      (if inst.inst_opcode = SGT \/ inst.inst_opcode = SLT
       then ao_signed_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
       else ao_unsigned_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT))
        = (lo,never,hi) /\ w <> never
Proof
  rpt strip_tac >> drule ao_cmp_flip_scan_origins >>
  simp[ao_cmp_origins_def, EVERY_MEM] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `ao_cmp_remove_cert _ _ _` mp_tac >>
  simp[ao_cmp_remove_cert_def, ao_cmp_source_def] >> strip_tac >>
  qexists_tac `i` >> gvs[] >> metis_tac[]
QED

Theorem ao_cmp_flip_scan_insert_origin:
  !dfg xs flips removes inserts id v cmp_id.
    ao_cmp_flip_scan dfg xs = (flips,removes,inserts) /\
    MEM (id,v,cmp_id) inserts ==>
    ?inst op w after lo never hi.
      MEM inst xs /\ inst.inst_id = cmp_id /\
      is_comparator inst.inst_opcode /\
      inst.inst_operands = [op; Lit w] /\ inst.inst_outputs = [v] /\
      dfg_get_uses dfg v = [after] /\
      after.inst_opcode = ASSERT /\ after.inst_id = id /\
      (if inst.inst_opcode = SGT \/ inst.inst_opcode = SLT
       then ao_signed_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT)
       else ao_unsigned_boundaries (inst.inst_opcode = GT \/ inst.inst_opcode = SGT))
        = (lo,never,hi) /\ w <> never
Proof
  rpt strip_tac >> drule ao_cmp_flip_scan_origins >>
  simp[ao_cmp_origins_def, EVERY_MEM] >> strip_tac >>
  first_x_assum drule >> strip_tac >>
  qpat_x_assum `ao_cmp_insert_cert _ _ _` mp_tac >>
  simp[ao_cmp_insert_cert_def, ao_cmp_source_def] >> strip_tac >>
  qexists_tac `i` >> gvs[] >> metis_tac[]
QED

(* At a visit, the flip may read the DFG of the function it rewrites instead
   of the DFG of the function with the visited operands resolved. *)
Theorem ao_visit_flip_dfg:
  fn_inst_ids_distinct fn /\
  FIND (\i. i.inst_id = id) (fn_insts fn) = SOME inst /\
  dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live inst] fn) /\
  out = ao_transform_inst dfg ra lbl idx live fr inst ==>
  ao_cmp_flip_function_supply dfg s out (ao_put id out fn) =
  ao_cmp_flip_function_supply (dfg_build_function (ao_put id out fn)) s out
    (ao_put id out fn)
Proof
  strip_tac >>
  qabbrev_tac `resolved = ao_resolve_iszero_inst live inst` >>
  (* A surviving comparison is the resolved instruction, possibly pre-flipped. *)
  `!i. (ao_pre_flip_inst i).inst_id = i.inst_id /\
       (is_comparator (ao_pre_flip_inst i).inst_opcode <=>
        is_comparator i.inst_opcode) /\
       set (operand_vars (ao_pre_flip_inst i).inst_operands) =
       set (operand_vars i.inst_operands)` by
    (gen_tac >> Cases_on `i.inst_operands` >> simp[ao_pre_flip_inst_def] >>
     Cases_on `t` >> simp[ao_pre_flip_inst_def] >>
     Cases_on `t'` >> simp[ao_pre_flip_inst_def] >>
     rpt (IF_CASES_TAC >> gvs[]) >>
     gvs[passSharedDefsTheory.is_comparator_def, pred_setTheory.EXTENSION,
         MEM_operand_vars_eq_Var, DISJ_COMM] >>
     gvs[passSharedDefsTheory.flip_comparison_opcode_def]) >>
  `!i. (ao_post_flip_inst i).inst_opcode = i.inst_opcode /\
       (is_comparator i.inst_opcode ==> ao_post_flip_inst i = i)` by
    (gen_tac >> Cases_on `i.inst_operands` >> simp[ao_post_flip_inst_def] >>
     Cases_on `t` >> simp[ao_post_flip_inst_def] >>
     Cases_on `t'` >> simp[ao_post_flip_inst_def] >>
     IF_CASES_TAC >> gvs[passSharedDefsTheory.is_comparator_def]) >>
  `!xs. EVERY (\i. ~is_comparator i.inst_opcode) (ao_post_flip_result xs) <=>
        EVERY (\i. ~is_comparator i.inst_opcode) xs` by
    (ho_match_mp_tac ao_post_flip_result_ind >> simp[ao_post_flip_result_def]) >>
  `!i xs. ao_opt_producer dfg i = SOME xs ==>
          EVERY (\j. ~is_comparator j.inst_opcode) xs` by
    (rpt gen_tac >> simp[ao_opt_producer_def] >> rpt strip_tac >>
     gvs[AllCaseEqs(), passSharedDefsTheory.is_comparator_def]) >>
  `!i. ao_peephole_inst dfg ra lbl idx fr i = [i] \/
       EVERY (\j. ~is_comparator j.inst_opcode)
         (ao_peephole_inst dfg ra lbl idx fr i)` by
    (gen_tac >> simp[ao_peephole_inst_def] >>
     rpt (IF_CASES_TAC >> simp[]) >>
     simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
          ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def,
          ao_opt_eq_def, ao_opt_comparator_def] >>
     rpt ((IF_CASES_TAC >> simp[]) ORELSE BasicProvers.TOP_CASE_TAC ORELSE
          (pairarg_tac >> simp[])) >>
     simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
          ao_cmp_prefer_iz_general_def] >>
     rpt (pairarg_tac >> simp[]) >>
     simp[passSharedDefsTheory.is_comparator_def]) >>
  `EVERY (\i. ~is_comparator i.inst_opcode) out \/
   (out = [resolved] /\ is_comparator resolved.inst_opcode) \/
   (out = [ao_pre_flip_inst resolved] /\ is_comparator resolved.inst_opcode)` by
    (qpat_x_assum `dfg = _` kall_tac >>
     qpat_x_assum `out = _` SUBST1_TAC >> simp[ao_transform_inst_def] >>
     qpat_x_assum `Abbrev (resolved = _)`
       (rewrite_tac o single o SYM o REWRITE_RULE[markerTheory.Abbrev_def]) >>
     Cases_on `resolved.inst_outputs = []` >> simp[]
     >- (Cases_on `is_comparator resolved.inst_opcode` >> simp[]) >>
     Cases_on `resolved.inst_opcode = ASSIGN \/ resolved.inst_opcode = PHI \/
               resolved.inst_opcode = PARAM` >> simp[]
     >- (Cases_on `is_comparator resolved.inst_opcode` >> simp[]) >>
     Cases_on `ao_opt_producer dfg resolved` >> simp[]
     >- (qpat_x_assum `!i. ao_peephole_inst _ _ _ _ _ i = _ \/ _`
           (qspec_then `ao_pre_flip_inst resolved` strip_assume_tac) >>
         Cases_on `is_comparator resolved.inst_opcode` >>
         fs[ao_post_flip_result_def]) >>
     metis_tac[]) >>
  qpat_x_assum `out = ao_transform_inst _ _ _ _ _ _ _` kall_tac
  >- (`!xs g. EVERY (\i. ~is_comparator i.inst_opcode) xs ==>
               ao_cmp_flip_scan g xs = ([],[],[])` by
        (Induct >> simp[ao_cmp_flip_scan_def]) >>
      simp[ao_cmp_flip_function_supply_def])
  >- fs[] >>
  qpat_x_assum `out = _` SUBST_ALL_TAC >>
  `inst.inst_id = id` by (imp_res_tac FIND_P >> fs[]) >>
  `resolved.inst_id = id` by simp[Abbr `resolved`, ao_resolve_iszero_inst_def] >>
  (* With distinct IDs, a use list is the instruction list filtered by its variable. *)
  `!g h i v. dfg_get_uses (dfg_add_use g h i) v =
     if h = v /\ ~MEM i (dfg_get_uses g v) then i::dfg_get_uses g v
     else dfg_get_uses g v` by
    (rpt gen_tac >> simp[dfg_add_use_def] >>
     Cases_on `MEM i (dfg_get_uses g h)` >> Cases_on `h = v` >>
     gvs[] >> simp[dfg_get_uses_def, FLOOKUP_UPDATE]) >>
  `!vs g i v. dfg_get_uses (dfg_add_uses g vs i) v =
     if MEM v vs /\ ~MEM i (dfg_get_uses g v) then i::dfg_get_uses g v
     else dfg_get_uses g v` by
    (Induct >> simp[dfg_add_uses_def] >> rpt gen_tac >>
     Cases_on `h = v` >> Cases_on `MEM i (dfg_get_uses g v)` >> simp[]) >>
  `!vs g i v. dfg_get_uses (dfg_set_inst_by_id (dfg_add_defs g vs i) i) v =
              dfg_get_uses g v` by
    (simp[dfg_set_inst_by_id_def, dfg_get_uses_def] >>
     Induct >> rw[dfg_add_defs_def]) >>
  `!xs g v. ALL_DISTINCT xs /\
            (!i. MEM i xs ==> ~MEM i (dfg_get_uses g v)) ==>
            dfg_get_uses (dfg_build_insts_rev g xs) v =
            REVERSE (FILTER (\i. MEM v (operand_vars i.inst_operands)) xs) ++
            dfg_get_uses g v` by
    (Induct >> simp[dfg_build_insts_rev_def] >> rpt strip_tac >>
     first_x_assum (qspecl_then
       [`dfg_set_inst_by_id
           (dfg_add_defs (dfg_add_uses g (operand_vars h.inst_operands) h)
             (FILTER (\v. v NOTIN FDOM g.dfg_defs) h.inst_outputs) h) h`, `v`]
       mp_tac) >>
     Cases_on `MEM v (operand_vars h.inst_operands)` >>
     simp[SNOC_APPEND, APPEND_ASSOC, DISJ_IMP_THM, FORALL_AND_THM] >>
     metis_tac[]) >>
  `!f v. ALL_DISTINCT (fn_insts f) ==>
         dfg_get_uses (dfg_build_function f) v =
         FILTER (\i. MEM v (operand_vars i.inst_operands)) (fn_insts f)` by
    (simp[dfg_build_function_def, dfg_build_insts_def] >> rpt strip_tac >>
     first_x_assum (qspecl_then [`REVERSE (fn_insts f)`, `dfg_empty`, `v`] mp_tac) >>
     simp[dfg_empty_def, dfg_get_uses_def, FILTER_REVERSE]) >>
  `!xs j. FLAT (MAP (\i. if i.inst_id = id then [j] else [i]) xs) =
          MAP (\i. if i.inst_id = id then j else i) xs` by
    (Induct >> simp[] >> rw[]) >>
  `!j. fn_insts (ao_put id [j] fn) =
       MAP (\i. if i.inst_id = id then j else i) (fn_insts fn)` by
    (simp[fn_insts_def, ao_put_def] >>
     qspec_tac (`fn.fn_blocks`, `bbs`) >> Induct >>
     simp[fn_insts_blocks_def, MAP_APPEND]) >>
  `!j. j.inst_id = id ==> ALL_DISTINCT (fn_insts (ao_put id [j] fn))` by
    (rpt strip_tac >> irule (ISPEC ``\i : instruction. i.inst_id`` ALL_DISTINCT_MAP) >>
     `MAP (\i. i.inst_id) (MAP (\i. if i.inst_id = id then j else i) (fn_insts fn)) =
      MAP (\i. i.inst_id) (fn_insts fn)` by
       (rw[MAP_MAP_o, combinTheory.o_DEF, MAP_EQ_f] >> IF_CASES_TAC >> fs[]) >>
     simp[] >> fs[fn_inst_ids_distinct_def, fn_insts_def, fn_insts_blocks_map_id]) >>
  qabbrev_tac `cmp = ao_pre_flip_inst resolved` >>
  qabbrev_tac `rebuilt = dfg_build_function (ao_put id [cmp] fn)` >>
  `cmp.inst_id = id /\ is_comparator cmp.inst_opcode /\
   set (operand_vars cmp.inst_operands) = set (operand_vars resolved.inst_operands)` by
    simp[Abbr `cmp`] >>
  qabbrev_tac `observed = \i : instruction.
    if i.inst_opcode = ISZERO \/ i.inst_opcode = ASSERT then SOME i else NONE` >>
  `observed cmp = observed resolved` by
    fs[Abbr `observed`, passSharedDefsTheory.is_comparator_def] >>
  (* The scan needs the use count and sees only ISZERO and ASSERT records. *)
  `!v. MAP observed (dfg_get_uses dfg v) = MAP observed (dfg_get_uses rebuilt v)` by
    (gen_tac >>
     `!j. j.inst_id = id ==>
          dfg_get_uses (dfg_build_function (ao_put id [j] fn)) v =
          FILTER (\i. MEM v (operand_vars i.inst_operands))
            (MAP (\i. if i.inst_id = id then j else i) (fn_insts fn))` by simp[] >>
     simp[Abbr `rebuilt`] >>
     qspec_tac (`fn_insts fn`, `xs`) >> Induct >> simp[] >>
     Cases_on `h.inst_id = id` >> simp[] >>
     `MEM v (operand_vars cmp.inst_operands) <=>
      MEM v (operand_vars resolved.inst_operands)` by
       fs[pred_setTheory.EXTENSION] >> IF_CASES_TAC >> simp[]) >>
  qpat_x_assum `dfg = _` kall_tac >>
  `!v. LENGTH (dfg_get_uses dfg v) = LENGTH (dfg_get_uses rebuilt v)` by
    (gen_tac >>
     first_x_assum (qspec_then `v`
       (mp_tac o AP_TERM ``LENGTH : instruction option list -> num``)) >>
     simp[]) >>
  `!v. LENGTH (dfg_get_uses dfg v) = 1 ==>
       (HD (dfg_get_uses dfg v) = HD (dfg_get_uses rebuilt v) \/
        ((HD (dfg_get_uses dfg v)).inst_opcode <> ISZERO /\
         (HD (dfg_get_uses dfg v)).inst_opcode <> ASSERT /\
         (HD (dfg_get_uses rebuilt v)).inst_opcode <> ISZERO /\
         (HD (dfg_get_uses rebuilt v)).inst_opcode <> ASSERT))` by
    (gen_tac >> qpat_x_assum `!v. MAP observed _ = MAP observed _`
       (qspec_then `v` mp_tac) >>
     Cases_on `dfg_get_uses dfg v` >> Cases_on `dfg_get_uses rebuilt v` >>
     simp[Abbr `observed`] >> rw[] >> fs[]) >>
  `!v. LENGTH (dfg_get_uses dfg v) = 1 ==>
       ((HD (dfg_get_uses dfg v)).inst_opcode = ASSERT <=>
        (HD (dfg_get_uses rebuilt v)).inst_opcode = ASSERT)` by
    (rpt strip_tac >> first_x_assum (drule_then strip_assume_tac) >> simp[]) >>
  `ao_cmp_flip_scan dfg [cmp] = ao_cmp_flip_scan rebuilt [cmp]` suffices_by
    simp[ao_cmp_flip_function_supply_def, Abbr `rebuilt`] >>
  simp[ao_cmp_flip_scan_def] >>
  Cases_on `cmp.inst_operands` >> simp[] >>
  rename1 `cmp.inst_operands = op::ops` >>
  Cases_on `ops` >> simp[] >>
  rename1 `cmp.inst_operands = op::arg::ops` >>
  Cases_on `ops` >> simp[] >> Cases_on `arg` >> simp[] >>
  Cases_on `cmp.inst_outputs` >> simp[] >>
  rename1 `cmp.inst_outputs = v::outs` >> Cases_on `outs` >> simp[] >>
  Cases_on `LENGTH (dfg_get_uses rebuilt v) = 1` >> simp[] >>
  qpat_x_assum `!v. LENGTH (dfg_get_uses dfg v) = 1 ==> _ \/ _`
    (qspec_then `v` mp_tac) >> simp[] >> strip_tac >> simp[]
QED
