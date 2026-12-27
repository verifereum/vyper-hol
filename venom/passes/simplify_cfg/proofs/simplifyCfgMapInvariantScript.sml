Theory simplifyCfgMapInvariant
Ancestors
  simplifyCfgInvariant simplifyCfgDefs simplifyCfgShape venomInst list

Theorem try_bypass_preserves_map_predicate:
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') ==>
  !succs f lm a.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a ==>
    Q (FST (try_bypass f lm a succs)) (FST (SND (try_bypass f lm a succs)))
Proof
  strip_tac >> Induct_on `succs` >> simp[try_bypass_def] >>
  rpt gen_tac >> strip_tac >>
  simp[Once try_bypass_def] >>
  Cases_on `lookup_block h f.fn_blocks` >> simp[] >>
  rename1 `lookup_block h f.fn_blocks = SOME b` >>
  `lookup_block b.bb_label f.fn_blocks = SOME b` by
    metis_tac[lookup_block_member_label] >>
  Cases_on `can_bypass_jump f a b` >> simp[] >>
  Cases_on `lookup_block (HD (bb_succs b)) f.fn_blocks` >> simp[] >>
  rename1 `lookup_block (HD (bb_succs b)) f.fn_blocks = SOME target` >>
  Cases_on `phi_values_agree a.bb_label b.bb_label target.bb_instructions` >>
  simp[] >>
  Cases_on `do_merge_jump f a b lm` >> simp[] >>
  PairCases_on `x` >> simp[] >> metis_tac[]
QED

Theorem collapse_dfs_preserves_map_predicate_joint:
  (!f lm a b g lm'.
    Q f lm /\ lookup_block a.bb_label f.fn_blocks = SOME a /\
    lookup_block b.bb_label f.fn_blocks = SOME b /\ can_bypass_jump f a b /\
    do_merge_jump f a b lm = SOME (g,lm') ==> Q g lm') /\
  (!f lm lbl next a b.
    Q f lm /\ lookup_block lbl f.fn_blocks = SOME a /\
    lookup_block next f.fn_blocks = SOME b /\ can_merge_blocks f a b ==>
    Q (f with fn_blocks := update_succ_phi_labels next lbl
      (replace_block lbl (merge_blocks a b) (remove_block next f.fn_blocks))
      (bb_succs (merge_blocks a b))) ((b.bb_label,lbl)::lm)) ==>
  (!f lm vis lbl. Q f lm ==>
    Q (FST (collapse_dfs f lm vis lbl)) (FST (SND (collapse_dfs f lm vis lbl)))) /\
  (!f lm vis succs. Q f lm ==>
    Q (FST (collapse_dfs_succs f lm vis succs))
      (FST (SND (collapse_dfs_succs f lm vis succs))))
Proof
  strip_tac >> ho_match_mp_tac collapse_dfs_ind >> conj_tac
  >- (rpt gen_tac >> strip_tac >> strip_tac >>
      PURE_ONCE_REWRITE_TAC[collapse_dfs_def] >> simp[NoAsms] >>
      Cases_on `lookup_block lbl f.fn_blocks` >> simp[] >>
      rename1 `lookup_block lbl f.fn_blocks = SOME bb` >>
      Cases_on `bb_succs bb`
      >- (gvs[try_bypass_def] >> Cases_on `MEM lbl vis` >> simp[] >>
          metis_tac[]) >>
      rename1 `bb_succs bb = next::rest` >> Cases_on `rest`
      >- (simp[] >> Cases_on `lookup_block next f.fn_blocks` >> simp[]
          >- (Cases_on `MEM lbl vis` >> simp[]) >>
          rename1 `lookup_block next f.fn_blocks = SOME b` >>
          Cases_on `can_merge_blocks f bb b`
          >- (gvs[] >> first_x_assum irule >> simp[] >>
              first_x_assum irule >> simp[] >> metis_tac[]) >>
          Cases_on `MEM lbl vis` >> simp[] >> gvs[]) >>
      `lookup_block bb.bb_label f.fn_blocks = SOME bb` by
        metis_tac[lookup_block_member_label] >>
      `Q (FST (try_bypass f lm bb (next::h::t)))
         (FST (SND (try_bypass f lm bb (next::h::t))))` by
        (irule try_bypass_preserves_map_predicate >> simp[] >> metis_tac[]) >>
      Cases_on `try_bypass f lm bb (next::h::t)` >>
      PairCases_on `r` >> Cases_on `r1` >> gvs[] >>
      Cases_on `MEM lbl vis` >> simp[] >> gvs[]) >>
  conj_tac
  >- (PURE_ONCE_REWRITE_TAC[collapse_dfs_def] >> simp[NoAsms]) >>
  rpt gen_tac >> strip_tac >> strip_tac >>
  PURE_ONCE_REWRITE_TAC[collapse_dfs_def] >> simp[NoAsms] >>
  Cases_on `collapse_dfs f lm vis lbl` >> PairCases_on `r` >> gvs[]
QED

(* The function-only statements follow by ignoring the event list.
   Check the instances against the existing statements without exporting copies. *)
val () =
  let
    fun function_only th =
      SIMP_RULE bool_ss [] (BETA_RULE
        (Q.INST [`Q` |-> `\(f : ir_function) (lm : (string # string) list). P f`] th))
      |> Q.INST [`P` |-> `Q`]
    fun check_instance current general =
      if aconv (concl current) (concl (function_only general)) then ()
      else raise Fail "Function-only collapse predicate statement changed"
  in
    check_instance try_bypass_preserves_predicate try_bypass_preserves_map_predicate;
    check_instance collapse_dfs_preserves_predicate_joint collapse_dfs_preserves_map_predicate_joint
  end
