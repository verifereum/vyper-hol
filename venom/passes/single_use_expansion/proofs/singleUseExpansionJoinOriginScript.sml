(* Source and operand shape of edit-map segments, including colliding keys. *)
Theory singleUseExpansionJoinOrigin
Ancestors
  singleUseExpansionJoinFold singleUseExpansionOperandSyntax venomFnInstsProofs
  singleUseExpansionDefs venomInst list rich_list finite_map pair

Definition sue_join_copy_def[local]:
  sue_join_copy a <=>
    ?op v. ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\
      a.inst_outputs = [v]
End

Definition sue_join_entry_origin_def[local]:
  sue_join_entry_origin fn id out <=>
    ?j pre ops. MEM j (fn_insts fn) /\ j.inst_id = id /\
      out = pre ++ [j with inst_operands := ops] /\
      EVERY sue_join_copy pre /\
      (!l. MEM (Label l) ops ==> MEM (Label l) j.inst_operands) /\
      (j.inst_opcode <> PHI ==>
       LIST_REL (\x y. !l. x = Label l <=> y = Label l) j.inst_operands ops)
End

Definition sue_join_map_origin_def[local]:
  sue_join_map_origin fn edits <=>
    !id out. FLOOKUP edits id = SOME out ==> sue_join_entry_origin fn id out
End

Theorem sue_join_map_origin_update[local]:
  sue_join_map_origin fn edits /\ sue_join_entry_origin fn id out ==>
  sue_join_map_origin fn (edits |+ (id,out))
Proof
  simp[sue_join_map_origin_def, FLOOKUP_UPDATE] >>
  strip_tac >> map_every qx_gen_tac [`key`, `value`] >>
  Cases_on `id = key` >> gvs[] >> strip_tac >> gvs[]
QED

Theorem sue_join_segment_entry_origin[local]:
  sue_join_map_origin fn edits /\ MEM inst (fn_insts fn) ==>
  sue_join_entry_origin fn inst.inst_id (sue_join_segment edits inst)
Proof
  strip_tac >> Cases_on `FLOOKUP edits inst.inst_id` >> simp[sue_join_segment_def]
  >- (simp[sue_join_entry_origin_def] >>
      qexistsl [`inst`, `inst.inst_operands`] >> simp[LIST_REL_refl]) >>
  fs[sue_join_map_origin_def]
QED

Theorem sue_join_entry_origin_insert[local]:
  sue_join_entry_origin fn id out /\ sue_join_copy copy ==>
  sue_join_entry_origin fn id (FRONT out ++ [copy; LAST out])
Proof
  pure_rewrite_tac[sue_join_entry_origin_def] >> strip_tac >>
  qexistsl [`j`, `pre ++ [copy]`, `ops`] >> simp[FRONT_APPEND, APPEND_ASSOC]
QED

Theorem sue_join_segment_front_copies[local]:
  sue_join_map_origin fn edits /\ MEM inst (fn_insts fn) ==>
  EVERY sue_join_copy (FRONT (sue_join_segment edits inst))
Proof
  strip_tac >> drule_all sue_join_segment_entry_origin >>
  rw[sue_join_entry_origin_def] >> simp[FRONT_APPEND]
QED

(* While traversing the edges, keep the original PHI separately from the map:
   it need not yet be the entry at its own key. *)
Definition sue_join_phi_origin_def[local]:
  sue_join_phi_origin inst phi <=>
    (?ops. phi = inst with inst_operands := ops) /\
    (!l. MEM (Label l) phi.inst_operands ==> MEM (Label l) inst.inst_operands)
End

Theorem sue_join_phi_origin_lupdate[local]:
  sue_join_phi_origin inst phi ==>
  sue_join_phi_origin inst
    (phi with inst_operands := LUPDATE (Var v) n phi.inst_operands)
Proof
  rw[sue_join_phi_origin_def]
  >- (qexists `LUPDATE (Var v) n ops` >> simp[]) >>
  fs[] >> drule MEM_LUPDATE_E >> simp[] >> metis_tac[]
QED

Theorem sue_join_phi_edge_origin[local]:
  sue_join_phi_origin inst phi /\ sue_join_map_origin fn edits ==>
  case sue_expand_phi_edge_supply fn.fn_blocks ids live (phi,g,edits,s) edge of
    (phi',_,edits',_) =>
      sue_join_phi_origin inst phi' /\ sue_join_map_origin fn edits'
Proof
  PairCases_on `edge` >> strip_tac >> simp[sue_expand_phi_edge_supply_def] >>
  IF_CASES_TAC >> simp[] >>
  Cases_on `lookup_block edge1 fn.fn_blocks` >> simp[] >>
  rename1 `lookup_block _ _ = SOME pred` >>
  Cases_on `REVERSE pred.bb_instructions` >> simp[] >>
  rename1 `REVERSE pred.bb_instructions = term::_` >>
  Cases_on `sue_alloc_assign_supply s (Var edge2)` >> PairCases_on `r` >>
  rename1 `sue_alloc_assign_supply s (Var v) = (copy,newop,s1)` >>
  drule sue_alloc_assign_supply_payload >> strip_tac >>
  simp[GSYM sue_join_segment_def] >>
  conj_tac >- simp[sue_join_phi_origin_lupdate] >>
  irule sue_join_map_origin_update >> simp[] >>
  irule sue_join_entry_origin_insert >> simp[sue_join_copy_def] >>
  irule sue_join_segment_entry_origin >> simp[] >>
  irule MEM_fn_insts >> qexists `pred` >>
  conj_tac >- metis_tac[selected_block_mem] >>
  `MEM term (REVERSE pred.bb_instructions)` by
    (pure_asm_rewrite_tac[] >> simp[]) >> fs[]
QED

Theorem sue_join_phi_edges_origin[local]:
  FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live) (phi,g,edits,s) edges =
    (phi',g',edits',s') /\
  sue_join_phi_origin inst phi /\ sue_join_map_origin fn edits ==>
  sue_join_phi_origin inst phi' /\ sue_join_map_origin fn edits'
Proof
  strip_tac >>
  `(case FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
          (phi,g,edits,s) edges of
      (p,_,m,_) => sue_join_phi_origin inst p /\ sue_join_map_origin fn m)`
    suffices_by simp[] >>
  match_mp_tac (CONV_RULE (DEPTH_CONV BETA_CONV) (Q.ISPEC
    `\(st : instruction # dfg_analysis # (num |-> instruction list) # ir_supply).
      case st of (p,_,m,_) =>
      sue_join_phi_origin inst p /\ sue_join_map_origin fn m`
    sue_join_foldl_preserves)) >>
  simp[] >> rpt gen_tac >> PairCases_on `st` >> simp[] >>
  metis_tac[sue_join_phi_edge_origin]
QED

Theorem sue_join_phi_entry_origin[local]:
  MEM inst (fn_insts fn) /\ inst.inst_opcode = PHI /\
  sue_join_phi_origin inst phi ==>
  sue_join_entry_origin fn inst.inst_id [phi]
Proof
  rw[sue_join_phi_origin_def, sue_join_entry_origin_def] >>
  qexistsl [`inst`, `ops`] >> fs[]
QED

Theorem sue_join_ordinary_entry_origin[local]:
  MEM inst (fn_insts fn) /\ sue_join_map_origin fn edits /\
  sue_expand_inst_supply g s inst = (out,s1) ==>
  sue_join_entry_origin fn inst.inst_id
    (FRONT (sue_join_segment edits inst) ++ out)
Proof
  strip_tac >> drule_all sue_join_segment_front_copies >> strip_tac >>
  drule (REWRITE_RULE [GSYM sue_join_copy_def] sue_expand_inst_supply_syntax) >> strip_tac >>
  pure_rewrite_tac[sue_join_entry_origin_def] >>
  qexistsl [`inst`, `FRONT (sue_join_segment edits inst) ++ pre`, `ops`] >>
  fs[APPEND_ASSOC] >> metis_tac[sue_label_rel_mem]
QED

Theorem sue_join_inst_origin[local]:
  MEM inst (fn_insts fn) /\ sue_join_map_origin fn edits ==>
  sue_join_map_origin fn
    (FST (SND (sue_expand_join_inst_supply fn.fn_blocks ids live (g,edits,s) inst)))
Proof
  strip_tac >> Cases_on `inst.inst_opcode = PHI` >> simp[sue_expand_join_inst_supply_def]
  >- (qmatch_goalsub_abbrev_tac `FOLDL _ _ edges` >>
      Cases_on `FOLDL (sue_expand_phi_edge_supply fn.fn_blocks ids live)
                  (inst,g,edits,s) edges` >> PairCases_on `r` >> simp[] >>
      `sue_join_phi_origin inst inst` by
        (simp[sue_join_phi_origin_def] >> qexists `inst.inst_operands` >> simp[]) >>
      drule_all sue_join_phi_edges_origin >> simp[] >> strip_tac >>
      irule sue_join_map_origin_update >> simp[] >>
      metis_tac[sue_join_phi_entry_origin]) >>
  Cases_on `sue_should_skip inst.inst_opcode` >> simp[] >>
  Cases_on `sue_expand_inst_supply g s inst` >> simp[] >>
  irule sue_join_map_origin_update >> simp[] >>
  `FRONT (sue_join_segment edits inst) =
     (case FLOOKUP edits inst.inst_id of NONE => [] | SOME out => FRONT out)` by
    (Cases_on `FLOOKUP edits inst.inst_id` >> simp[sue_join_segment_def]) >>
  metis_tac[sue_join_ordinary_entry_origin]
QED

Definition sue_join_state_origin_def[local]:
  sue_join_state_origin fn state <=> sue_join_map_origin fn (FST (SND state))
End

Theorem sue_join_fold_map_origin[local]:
  sue_join_state_origin fn (sue_join_fold fn s)
Proof
  irule sue_join_fold_preserves >>
  conj_tac >- simp[sue_join_state_origin_def, sue_join_map_origin_def] >>
  rpt gen_tac >> PairCases_on `st` >> simp[sue_join_state_origin_def] >>
  metis_tac[sue_join_inst_origin]
QED

Theorem sue_join_fold_segment_origin:
  MEM inst (fn_insts fn) /\ sue_join_fold fn s = (g,edits,s') ==>
  ?j pre ops. MEM j (fn_insts fn) /\ j.inst_id = inst.inst_id /\
    sue_join_segment edits inst = pre ++ [j with inst_operands := ops] /\
    EVERY (\a. ?op v. ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v]) pre /\
    (!l. MEM (Label l) ops ==> MEM (Label l) j.inst_operands) /\
    (j.inst_opcode <> PHI ==>
     LIST_REL (\x y. !l. x = Label l <=> y = Label l) j.inst_operands ops)
Proof
  strip_tac >>
  `sue_join_map_origin fn edits` by
    (mp_tac sue_join_fold_map_origin >> simp[sue_join_state_origin_def]) >>
  drule_all sue_join_segment_entry_origin >>
  simp[sue_join_entry_origin_def, GSYM sue_join_copy_def, ETA_THM]
QED

Theorem sue_join_fold_segment_source:
  fn_inst_ids_distinct fn /\ MEM inst (fn_insts fn) /\
  sue_join_fold fn s = (g,edits,s') ==>
  ?pre ops. sue_join_segment edits inst = pre ++ [inst with inst_operands := ops] /\
    EVERY (\a. ?op v. ((?w. op = Var w) \/ (?w. op = Lit w)) /\
      a.inst_opcode = ASSIGN /\ a.inst_operands = [op] /\ a.inst_outputs = [v]) pre /\
    (!l. MEM (Label l) ops ==> MEM (Label l) inst.inst_operands) /\
    (inst.inst_opcode <> PHI ==>
     LIST_REL (\x y. !l. x = Label l <=> y = Label l) inst.inst_operands ops)
Proof
  strip_tac >> drule_all sue_join_fold_segment_origin >> strip_tac >>
  `j = inst` by metis_tac[fn_insts_id_unique] >>
  qexistsl [`pre`, `ops`] >> gvs[]
QED
