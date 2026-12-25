(*
 * Executable checks for Mem2Var's two text premises, m2v_promotable_wf and
 * m2v_return_size_bounded.  STATED, NOT PROVED: every Theorem here ends in
 * `cheat`.
 *
 * The store check is the every-path form of writes_on_all_paths.  A load of a
 * slot passes when a store to the slot is earlier in its block, or its block
 * cannot be reached from the entry along blocks with no store to the slot.
 * The search is the one of defsReachCheck, for any predicate on instructions
 * in place of "writes v".
 *)
Theory mem2varCheck
Ancestors
  mem2varDefs defsReachCheck dfgDefs venomWf venomInst list

(* ===== Blocks reached along blocks with no instruction in P ===== *)

(* One sweep: add the successors of each block in R with no instruction in P. *)
Definition avoid_sweep_by_def:
  avoid_sweep_by P [] R = R /\
  avoid_sweep_by P (bb::bbs) R =
    avoid_sweep_by P bbs
      (if MEM bb.bb_label R /\ ~EXISTS P bb.bb_instructions then
         FILTER (\s. ~MEM s R) (bb_succs bb) ++ R
       else R)
End

(* Sweep until nothing is added; NONE when the fuel runs out first. *)
Definition avoid_reach_by_def:
  avoid_reach_by P bbs (0:num) R = NONE /\
  avoid_reach_by P bbs (SUC n) R =
    let R' = avoid_sweep_by P bbs R in
    if LENGTH R' = LENGTH R then SOME R else avoid_reach_by P bbs n R'
End

(* The landed search is the instance "writes v". *)
Theorem avoid_reach_by_writes:
  !v bbs n R.
    avoid_reach_by (\inst. MEM v inst.inst_outputs) bbs n R =
    avoid_reach v bbs n R
Proof
  gen_tac >>
  `!bbs R. avoid_sweep_by (\inst. MEM v inst.inst_outputs) bbs R =
           avoid_sweep v bbs R` by
    (Induct >> simp[avoid_sweep_by_def, avoid_sweep_def, bb_writes_def]) >>
  gen_tac >> Induct >> simp[avoid_reach_by_def, avoid_reach_def]
QED

(* ===== Store before load ===== *)

Definition m2v_slot_store_def:
  m2v_slot_store alloca_out inst <=>
    inst.inst_opcode = MSTORE /\ MEM (Var alloca_out) inst.inst_operands
End

Definition m2v_slot_load_def:
  m2v_slot_load alloca_out inst <=>
    (inst.inst_opcode = MLOAD \/ inst.inst_opcode = RETURN) /\
    MEM (Var alloca_out) inst.inst_operands
End

(* Every load of the slot follows a store to it in the list. *)
Definition m2v_loads_after_store_def:
  m2v_loads_after_store alloca_out [] = T /\
  m2v_loads_after_store alloca_out (inst::rest) =
    (m2v_slot_store alloca_out inst \/
     ~m2v_slot_load alloca_out inst /\ m2v_loads_after_store alloca_out rest)
End

(* R holds every block that some path from the entry reaches with no store to
   the slot before it. *)
Definition m2v_stores_before_loads_check_def:
  m2v_stores_before_loads_check fn alloca_out <=>
    case fn.fn_blocks of
      [] => T
    | entry_bb :: _ =>
        case avoid_reach_by (m2v_slot_store alloca_out) fn.fn_blocks
               (avoid_fuel fn.fn_blocks) [entry_bb.bb_label] of
          NONE => F
        | SOME R =>
            EVERY (\bb. ~MEM bb.bb_label R \/
                        m2v_loads_after_store alloca_out bb.bb_instructions)
              fn.fn_blocks
End

Definition m2v_promotable_wf_check_def:
  m2v_promotable_wf_check fn <=>
    let dfg = dfg_build_function fn in
    EVERY
      (\inst.
         case (inst.inst_outputs, inst.inst_operands) of
           ([alloca_out], [Lit size_word]) =>
             inst.inst_opcode = ALLOCA /\ size_word = 32w /\
             m2v_can_promote_alloca alloca_out
               (dfg_get_uses dfg alloca_out) ==>
             m2v_stores_before_loads_check fn alloca_out
         | _ => T)
      (fn_insts fn)
End

Triviality avoid_sweep_by_extends:
  !bbs R P. ?added. avoid_sweep_by P bbs R = added ++ R
Proof
  Induct >- (simp[avoid_sweep_by_def] >> qexists_tac `[]` >> simp[]) >>
  simp[avoid_sweep_by_def] >> rpt gen_tac >> IF_CASES_TAC >> simp[] >>
  qmatch_goalsub_abbrev_tac `avoid_sweep_by P bbs R0` >>
  first_x_assum (qspecl_then [`R0`, `P`] strip_assume_tac) >>
  simp[Abbr `R0`] >> metis_tac[APPEND_ASSOC]
QED

Triviality avoid_sweep_by_mono:
  !x R P bbs. MEM x R ==> MEM x (avoid_sweep_by P bbs R)
Proof
  rpt strip_tac >>
  qspecl_then [`bbs`, `R`, `P`] strip_assume_tac avoid_sweep_by_extends >>
  simp[]
QED

Triviality avoid_sweep_by_successors:
  !bbs R bb s P.
    MEM bb bbs /\ MEM bb.bb_label R /\ ~EXISTS P bb.bb_instructions /\
    MEM s (bb_succs bb) ==> MEM s (avoid_sweep_by P bbs R)
Proof
  Induct >> rw[avoid_sweep_by_def] >> gvs[]
  >- (irule avoid_sweep_by_mono >> simp[MEM_FILTER] >> metis_tac[]) >>
  first_x_assum irule >> simp[] >> qexists_tac `bb` >> simp[] >>
  fs[EXISTS_MEM, EVERY_MEM, combinTheory.o_DEF] >> metis_tac[]
QED

Triviality avoid_reach_by_closed:
  !n R R' P bbs. avoid_reach_by P bbs n R = SOME R' ==>
    (!x. MEM x R ==> MEM x R') /\
    (!bb s. MEM bb bbs /\ MEM bb.bb_label R' /\ ~EXISTS P bb.bb_instructions /\
            MEM s (bb_succs bb) ==> MEM s R')
Proof
  Induct >> simp[avoid_reach_by_def] >> rpt gen_tac >> IF_CASES_TAC >>
  strip_tac
  >- (gvs[] >> rpt strip_tac >>
      qspecl_then [`bbs`, `R`, `bb`, `s`, `P`] mp_tac avoid_sweep_by_successors >> simp[] >>
      qspecl_then [`bbs`, `R`, `P`] strip_assume_tac avoid_sweep_by_extends >>
      gvs[]) >>
  first_x_assum drule >> strip_tac >> fs[] >>
  metis_tac[avoid_sweep_by_mono]
QED

Triviality avoid_by_closed_path:
  !rest a fn P R.
    (!bb s. MEM bb fn.fn_blocks /\ MEM bb.bb_label R /\ ~EXISTS P bb.bb_instructions /\
            MEM s (bb_succs bb) ==> MEM s R) /\
    MEM a R /\ is_fn_path fn (a::rest) /\
    (!x bb. MEM x (FRONT (a::rest)) /\ MEM bb fn.fn_blocks /\
            bb.bb_label = x ==> ~EXISTS P bb.bb_instructions) ==>
    MEM (LAST (a::rest)) R
Proof
  Induct >> simp[] >> rpt gen_tac >> strip_tac >>
  gvs[is_fn_path_def, fn_cfg_edge_def] >>
  `MEM h R` by metis_tac[] >>
  first_x_assum (qspecl_then [`h`, `fn`, `P`, `R`] mp_tac) >>
  simp[LAST_DEF] >> Cases_on `rest` >> gvs[] >> disch_then irule >> first_assum ACCEPT_TAC
QED

Triviality m2v_loads_after_store_el:
  !insts ao j.
    m2v_loads_after_store ao insts /\ j < LENGTH insts /\
    m2v_slot_load ao (EL j insts) ==>
    ?i. i < j /\ m2v_slot_store ao (EL i insts)
Proof
  Induct >> simp[] >> rpt gen_tac >>
  Cases_on `j`
  >- (Cases_on `h.inst_opcode = MSTORE` >>
      simp[m2v_loads_after_store_def, m2v_slot_load_def, m2v_slot_store_def] >>
      metis_tac[]) >>
  simp[m2v_loads_after_store_def] >> strip_tac
  >- (qexists_tac `0` >> simp[]) >>
  first_x_assum drule_all >> strip_tac >>
  qexists_tac `SUC i` >> simp[]
QED

Triviality m2v_stores_before_loads_check_sound:
  !fn ao. m2v_stores_before_loads_check fn ao ==> m2v_stores_dominate_loads fn ao
Proof
  simp[m2v_stores_dominate_loads_def, GSYM m2v_slot_load_def] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  Cases_on `fn.fn_blocks` >> fs[m2v_stores_before_loads_check_def] >>
  rename1 `fn.fn_blocks = entry::blocks` >>
  Cases_on `avoid_reach_by (m2v_slot_store ao) (entry::blocks)
              (avoid_fuel (entry::blocks)) [entry.bb_label]` >> fs[] >>
  rename1 `avoid_reach_by _ _ _ _ = SOME reached` >>
  drule_then strip_assume_tac avoid_reach_by_closed >>
  `MEM entry.bb_label reached` by fs[] >>
  (Cases_on `MEM bb.bb_label reached`
   >- (`m2v_loads_after_store ao bb.bb_instructions` by
         (Cases_on `bb = entry` >> fs[] >>
          qpat_assum `EVERY _ blocks` (mp_tac o Q.SPEC `bb` o REWRITE_RULE [EVERY_MEM]) >>
          simp[]) >>
       qpat_assum `MEM load_inst bb.bb_instructions`
         (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
       gvs[] >> drule_all m2v_loads_after_store_el >> strip_tac >>
       simp[writes_on_all_paths_def, GSYM m2v_slot_store_def] >>
       rpt strip_tac >> disj2_tac >>
       metis_tac[arithmeticTheory.LESS_TRANS]) >>
   simp[writes_on_all_paths_def, GSYM m2v_slot_store_def,
        fn_entry_label_def, entry_block_def] >>
   rpt strip_tac >> disj1_tac >> CCONTR_TAC >>
   `MEM (LAST path) reached` by
     (Cases_on `path` >- fs[] >>
      qspecl_then [`t`, `h`, `fn`, `m2v_slot_store ao`, `reached`] mp_tac
        avoid_by_closed_path >>
      impl_tac >- (asm_rewrite_tac[HD] >> conj_tac >- fs[] >> rpt strip_tac >>
                   qpat_assum `MEM x (FRONT _)` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
                   `n < LENGTH t /\ EL n (h::t) = x` by
                     (fs[LENGTH_FRONT] >> irule (GSYM rich_listTheory.EL_FRONT) >> simp[LENGTH_FRONT]) >>
                   fs[EXISTS_MEM] >> metis_tac[MEM]) >> simp[]) >>
   gvs[] >> metis_tac[])
QED

Theorem m2v_promotable_wf_check_sound:
  !fn. m2v_promotable_wf_check fn ==> m2v_promotable_wf fn
Proof
  simp[m2v_promotable_wf_check_def, m2v_promotable_wf_def, EVERY_MEM] >>
  rpt strip_tac >> irule m2v_stores_before_loads_check_sound >>
  first_x_assum (qspec_then `inst` mp_tac) >> simp[]
QED

(* ===== Return size ===== *)

Definition m2v_return_size_check_def:
  m2v_return_size_check fn <=>
    let promos = m2v_promo_list fn in
    EVERY
      (\bb. EVERY
         (\inst.
            inst.inst_opcode = RETURN ==>
            EVERY
              (\(ao, pvar, sz).
                 sz = 32 /\ MEM (Var ao) inst.inst_operands ==>
                 case inst.inst_operands of
                   [Var v; Lit n] => v = ao /\ w2n n <= sz
                 | _ => F)
              promos)
         bb.bb_instructions)
      fn.fn_blocks
End

Theorem m2v_return_size_check_sound:
  !fn. m2v_return_size_check fn ==> m2v_return_size_bounded fn
Proof
  simp[m2v_return_size_check_def, m2v_return_size_bounded_def, EVERY_MEM, pairTheory.FORALL_PROD] >>
  rpt gen_tac >> strip_tac >> rpt gen_tac >> strip_tac >>
  first_x_assum (qspec_then `bb` mp_tac) >> simp[] >>
  disch_then (qspec_then `inst` mp_tac) >> simp[] >>
  disch_then (qspecl_then [`ao`, `pvar`] mp_tac) >>
  asm_rewrite_tac[] >> rpt (CASE_TAC >> fs[])
QED
