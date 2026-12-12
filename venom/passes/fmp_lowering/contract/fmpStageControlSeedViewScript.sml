(* The per-block view of context-entry seed installation. *)
Theory fmpStageControlSeedView
Ancestors
  fmpEntryRootPhase fmpLowerDefs venomInst venomExecSemantics venomExecProofs
  list rich_list finite_map

Theorem fmp_seed_lookup_none[local]:
  FLOOKUP roots lbl = NONE ==>
  lookup_block lbl (fmp_install_entry_roots entry roots blocks) =
  lookup_block lbl blocks
Proof
  Induct_on `blocks` >> simp[fmp_install_entry_roots_def, lookup_block_def, FIND_thm] >>
  rpt strip_tac >> Cases_on `h.bb_label = lbl` >>
  Cases_on `FLOOKUP roots h.bb_label` >> gvs[fmp_install_entry_roots_def, lookup_block_def]
QED

Theorem fmp_seed_phi_cut[local]:
  !xs r. r.inst_opcode = INITIAL_FMP ==>
    phi_prefix_length (TAKE (phi_prefix_length xs) xs ++ [r] ++
                       DROP (phi_prefix_length xs) xs) = phi_prefix_length xs
Proof
  Induct >- simp[phi_prefix_length_def] >>
  rpt strip_tac >> Cases_on `h.inst_opcode = PHI` >> gvs[phi_prefix_length_def]
QED

Theorem fmp_seed_param_cut[local]:
  r.inst_opcode = INITIAL_FMP ==>
  FILTER (\i. is_param_opcode i.inst_opcode)
         (TAKE n xs ++ [r] ++ DROP n xs) =
  FILTER (\i. is_param_opcode i.inst_opcode) xs
Proof
  strip_tac >> simp[FILTER_APPEND, is_param_opcode_iff] >>
  pure_rewrite_tac[GSYM FILTER_APPEND, TAKE_DROP] >> REFL_TAC
QED

Theorem fmp_seed_delete_insert[local]:
  n <= LENGTH xs ==>
  TAKE n (TAKE n xs ++ [r] ++ DROP n xs) ++
  DROP (SUC n) (TAKE n xs ++ [r] ++ DROP n xs) = xs
Proof
  strip_tac >> simp[TAKE_APPEND1, DROP_APPEND2, LENGTH_TAKE, TAKE_TAKE_MIN,
                    arithmeticTheory.ADD1, TAKE_DROP]
QED

Theorem fmp_control_entry_seed_view:
  lookup_block lbl blocks = SOME pre /\
  (!r. FLOOKUP roots lbl = SOME r ==> r.inst_opcode = INITIAL_FMP) ==>
  ?post. lookup_block lbl (fmp_install_entry_roots entry_label roots blocks) = SOME post /\
    case FLOOKUP roots lbl of
      NONE => post = pre
    | SOME r =>
        ?n. post.bb_instructions =
              TAKE n pre.bb_instructions ++ [r] ++ DROP n pre.bb_instructions /\
            n = (if lbl = entry_label then
                   LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) pre.bb_instructions)
                 else phi_prefix_length pre.bb_instructions) /\
            n = (if lbl = entry_label then
                   LENGTH (FILTER (\i. is_param_opcode i.inst_opcode) post.bb_instructions)
                 else phi_prefix_length post.bb_instructions) /\
            TAKE n post.bb_instructions ++ DROP (SUC n) post.bb_instructions =
              pre.bb_instructions
Proof
  strip_tac >> Cases_on `FLOOKUP roots lbl`
  >- (qexists_tac `pre` >> simp[fmp_seed_lookup_none]) >>
  rename1 `FLOOKUP roots lbl = SOME seed` >>
  `seed.inst_opcode = INITIAL_FMP` by fs[] >>
  drule_all fmp_install_entry_root_lookup >>
  disch_then (qspec_then `entry_label` strip_assume_tac) >>
  Cases_on `lbl = entry_label` >>
  gvs[fmp_seed_param_cut, fmp_seed_phi_cut, fmp_seed_delete_insert,
      phi_prefix_length_le, LENGTH_FILTER_LEQ]
QED
