Theory loadElimSolverProvenance
Ancestors
  loadElimLatticeSoundHelpers loadElimDefs loadElimTransferProvenance
  loadElimConvergence loadElimOverwriteProofs dfOverwriteProofs
  dfAnalyzeProps dfAnalyzeProofs dfAnalyzeDefs cfgDefs venomWf venomInst
  venomExecProofs finite_map list rich_list

Theorem le_join_selected_lookup:
  b = SOME m /\
  FLOOKUP (unwrap_load_lattice (load_join a b)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  strip_tac >> gvs[] >> Cases_on `a` >>
  gvs[load_join_def, unwrap_load_lattice_def] >>
  drule load_join_raw_lookup >> strip_tac >> gvs[] >>
  metis_tac[mem_operand_list_union]
QED

Theorem le_join_selected_lookup_left:
  a = SOME m /\
  FLOOKUP (unwrap_load_lattice (load_join a b)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  strip_tac >> gvs[] >> Cases_on `b` >>
  gvs[load_join_def, unwrap_load_lattice_def] >>
  drule load_join_raw_lookup >> strip_tac >> gvs[] >>
  metis_tac[mem_operand_list_union]
QED

Theorem le_join_fold_lookup_acc[local]:
  !xs m vs.
  FLOOKUP (unwrap_load_lattice (FOLDL load_join (SOME m) xs)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  Induct_on `xs` >- (simp[unwrap_load_lattice_def] >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  Cases_on `h` >> gvs[load_join_def] >>
  first_x_assum drule >> strip_tac >>
  drule load_join_raw_lookup >> strip_tac >> gvs[] >>
  metis_tac[mem_operand_list_union]
QED

Theorem le_join_fold_selected_lookup_general[local]:
  !xs a vs.
  MEM (SOME m) xs /\
  FLOOKUP (unwrap_load_lattice (FOLDL load_join a xs)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  Induct_on `xs` >- simp[] >>
  rpt gen_tac >> simp[] >> strip_tac
  >- (gvs[] >>
      Cases_on `a` >> gvs[load_join_def] >>
      drule le_join_fold_lookup_acc >> simp[] >> strip_tac >>
      drule load_join_raw_lookup >> strip_tac >> gvs[] >>
      metis_tac[mem_operand_list_union]) >>
  first_x_assum drule >> simp[] >> metis_tac[]
QED

Theorem le_join_fold_selected_lookup:
  MEM (SOME m) xs /\
  FLOOKUP (unwrap_load_lattice (FOLDL load_join NONE xs)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  metis_tac[le_join_fold_selected_lookup_general]
QED

Theorem le_boundary_absorbed_lookup:
  boundary = load_join boundary (SOME exit) /\
  FLOOKUP (unwrap_load_lattice boundary) k = SOME vs ==>
  ?ws. FLOOKUP exit k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  metis_tac[le_join_selected_lookup]
QED

Theorem le_analyze_points[local]:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  df_at NONE (load_analyze ctx fn) lbl 0 =
    SOME (le_input_map fn (load_analyze ctx fn) lbl) /\
  (!i. i < LENGTH bb.bb_instructions ==>
    df_at NONE (load_analyze ctx fn) lbl (SUC i) =
      load_transfer ctx (EL i bb.bb_instructions) (df_at NONE (load_analyze ctx fn) lbl i)) /\
  df_at NONE (load_analyze ctx fn) lbl (LENGTH bb.bb_instructions) =
    FST (df_fold_block Forward (load_transfer ctx) lbl bb.bb_instructions
      (SOME (le_input_map fn (load_analyze ctx fn) lbl)))
Proof
  strip_tac >>
  mp_tac (Q.INST
    [`iteration` |-> `<|di_missing_neighbor := SOME (SOME FEMPTY);
                         di_overwrite := T; di_entry_only := F|>`,
     `bottom` |-> `NONE`, `join` |-> `load_join`,
     `transfer` |-> `load_transfer`, `edge_transfer` |-> `load_edge_transfer`,
     `entry` |-> `OPTION_MAP (λl. (l,SOME FEMPTY)) (fn_entry_label fn)`,
     `result` |-> `load_analyze ctx fn`,
     `joined` |-> `SOME (le_input_map fn (load_analyze ctx fn) lbl)`]
    (Q.INST_TYPE [`:'a` |-> `:(load_key |-> operand list) option`,
                  `:'b` |-> `:load_context`] df_analyze_with_forward_points)) >>
  simp[GSYM (SRULE [LET_THM] load_analyze_def), le_joined_with_entry]
QED

Theorem le_analyze_prefix_fold:
  !n. wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions ==>
  df_at NONE (load_analyze ctx fn) lbl n =
  FOLDL (\ll i. load_transfer ctx i ll)
    (df_at NONE (load_analyze ctx fn) lbl 0) (TAKE n bb.bb_instructions)
Proof
  Induct >- simp[] >> rpt strip_tac >>
  `df_at NONE (load_analyze ctx fn) lbl (SUC n) =
    load_transfer ctx (EL n bb.bb_instructions)
      (df_at NONE (load_analyze ctx fn) lbl n)` by
    (drule_all le_analyze_points >> simp[arithmeticTheory.LESS_EQ]) >>
  `n <= LENGTH bb.bb_instructions` by simp[] >>
  first_x_assum drule_all >> strip_tac >>
  simp[TAKE_SUC, FOLDL_APPEND]
QED

Theorem le_analyze_boundary_at_exit:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  df_boundary NONE (load_analyze ctx fn) lbl =
    df_at NONE (load_analyze ctx fn) lbl (LENGTH bb.bb_instructions)
Proof
  strip_tac >> drule_all le_analyze_points >> strip_tac >>
  `le_overwrite_process ctx fn lbl (load_analyze ctx fn) = load_analyze ctx fn` by
    metis_tac[le_load_analyze_fixpoint, worklistDefsTheory.is_fixpoint_def] >>
  `df_boundary NONE (le_overwrite_process ctx fn lbl (load_analyze ctx fn)) lbl =
    FST (df_fold_block Forward (load_transfer ctx) lbl bb.bb_instructions
      (SOME (le_input_map fn (load_analyze ctx fn) lbl)))` by
    (qpat_x_assum `le_overwrite_process _ _ _ _ = _` kall_tac >>
     simp[le_overwrite_process_def, df_process_overwrite_boundary, le_joined_with_entry]) >>
  metis_tac[]
QED

Theorem le_analyze_entry_join:
  wf_function fn /\ MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb ==>
  df_at NONE (load_analyze ctx fn) lbl 0 =
    SOME (le_input_map fn (load_analyze ctx fn) lbl)
Proof
  strip_tac >> drule_all le_analyze_points >> simp[]
QED

Theorem le_analyze_boundary_fold:
  wf_function fn /\ MEM bb fn.fn_blocks /\
  MEM bb.bb_label (cfg_analyze fn).cfg_dfs_pre ==>
  df_boundary NONE (load_analyze ctx fn) bb.bb_label =
    FOLDL (λll i. load_transfer ctx i ll)
      (SOME (le_input_map fn (load_analyze ctx fn) bb.bb_label)) bb.bb_instructions
Proof
  strip_tac >>
  `lookup_block bb.bb_label fn.fn_blocks = SOME bb` by
    (irule MEM_lookup_block >> gvs[wf_function_def, fn_labels_def]) >>
  `df_at NONE (load_analyze ctx fn) bb.bb_label (LENGTH bb.bb_instructions) =
    FOLDL (λll i. load_transfer ctx i ll)
      (df_at NONE (load_analyze ctx fn) bb.bb_label 0) bb.bb_instructions` by
    (mp_tac (Q.INST [`lbl` |-> `bb.bb_label`] (Q.SPEC `LENGTH bb.bb_instructions` le_analyze_prefix_fold)) >>
     simp[TAKE_LENGTH_ID]) >>
  metis_tac[le_analyze_boundary_at_exit, le_analyze_entry_join]
QED

Theorem le_analyze_selected_predecessor:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  MEM pred (cfg_preds_of (cfg_analyze fn) lbl) /\
  df_boundary NONE (load_analyze ctx fn) pred = SOME m /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl 0)) k = SOME vs ==>
  ?ws. FLOOKUP m k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  strip_tac >> drule_all le_analyze_entry_join >> strip_tac >> gvs[] >>
  Cases_on `fn_entry_label fn = SOME lbl` >-
    gvs[le_input_map_def, unwrap_load_lattice_def] >>
  `MEM (SOME m)
       (MAP (λp. SOME (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) p)))
            (cfg_preds_of (cfg_analyze fn) lbl))` by
    (simp[MEM_MAP] >> qexists_tac `pred` >> simp[unwrap_load_lattice_def]) >>
  drule le_join_fold_selected_lookup >>
  Cases_on `cfg_preds_of (cfg_analyze fn) lbl` >> gvs[] >>
  gvs[le_input_map_def, load_join_def, le_fold_join_some,
      unwrap_load_lattice_def, combinTheory.o_DEF]
QED

Theorem le_analyze_selected_exit:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  df_at NONE (load_analyze ctx fn) lbl (LENGTH bb.bb_instructions) = SOME exit /\
  FLOOKUP (unwrap_load_lattice (df_boundary NONE (load_analyze ctx fn) lbl)) k = SOME vs ==>
  ?ws. FLOOKUP exit k = SOME ws /\ (!v. MEM v ws ==> MEM v vs)
Proof
  strip_tac >> drule_all le_analyze_boundary_at_exit >>
  disch_then (qspec_then `ctx` assume_tac) >> gvs[unwrap_load_lattice_def]
QED

Theorem le_analyze_multivalue_prefix:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  m <= n /\ n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME vs /\
  1 < LENGTH vs ==>
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl m)) k = SOME vs
Proof
  rpt strip_tac >>
  `m <= LENGTH bb.bb_instructions` by decide_tac >>
  `df_at NONE (load_analyze ctx fn) lbl m =
   FOLDL (\ll i. load_transfer ctx i ll)
     (df_at NONE (load_analyze ctx fn) lbl 0) (TAKE m bb.bb_instructions)` by
    (irule le_analyze_prefix_fold >> simp[]) >>
  `df_at NONE (load_analyze ctx fn) lbl n =
   FOLDL (\ll i. load_transfer ctx i ll)
     (df_at NONE (load_analyze ctx fn) lbl 0) (TAKE n bb.bb_instructions)` by
    (irule le_analyze_prefix_fold >> simp[]) >>
  `TAKE n bb.bb_instructions = TAKE m bb.bb_instructions ++
     DROP m (TAKE n bb.bb_instructions)` by
    metis_tac[TAKE_DROP, TAKE_TAKE_T] >>
  gvs[] >> irule le_transfer_fold_multivalue_prefix >> metis_tac[]
QED

Theorem le_analyze_multivalue_origin:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME vs /\
  1 < LENGTH vs ==>
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl 0)) k = SOME vs
Proof
  strip_tac >> irule le_analyze_multivalue_prefix >> simp[] >> metis_tac[]
QED

Theorem le_analyze_singleton_origin:
  wf_function fn /\
  MEM lbl (cfg_analyze fn).cfg_dfs_pre /\
  lookup_block lbl fn.fn_blocks = SOME bb /\
  n <= LENGTH bb.bb_instructions /\
  FLOOKUP (unwrap_load_lattice (df_at NONE (load_analyze ctx fn) lbl n)) k = SOME [v] ==>
  (!p q. TAKE n bb.bb_instructions = p ++ q ==>
    FLOOKUP (unwrap_load_lattice
      (FOLDL (\ll i. load_transfer ctx i ll)
        (df_at NONE (load_analyze ctx fn) lbl 0) p)) k = SOME [v]) \/
  (?before inst after.
    TAKE n bb.bb_instructions = before ++ inst::after /\
    le_transfer_generates ctx inst k v /\
    !p q. after = p ++ q ==>
      FLOOKUP (unwrap_load_lattice
        (FOLDL (\ll i. load_transfer ctx i ll)
          (df_at NONE (load_analyze ctx fn) lbl 0) (before ++ inst::p))) k = SOME [v])
Proof
  rpt strip_tac >> drule_all le_analyze_prefix_fold >> strip_tac >>
  gvs[] >> drule le_transfer_fold_singleton_origin >> simp[]
QED
