(*
 * Scratch: the steps of AlgebraicOptimization's fold, over the pass's own
 * definitions (ao_places, ao_put, ao_live_targets, ao_visit).  f0 is the
 * function the fold starts from, after the offset step; an invariant ties the
 * function the fold carries to f0, rewritten prefix against untouched rest.
 *
 * The definitions below are only what the statements need.  They are not the
 * definition of the pass, and nothing else may cite them.
 *
 * The comparator arm is one named hypothesis: ao_visit_tracks at
 * is_comparator.
 *)
Theory algebraicOptFoldStepScratch
Ancestors
  algebraicOptDefs algebraicOptReachabilityProofs algebraicOptRelationProofs
  algebraicOptChainProofs algebraicOptChainAvailabilityProofs venomExecProps
  algebraicOptTraceProofs
  algebraicOptCmpChunkProofs algebraicOptCmpPhiProofs o2UnitShapeDefs passSharedDefs
  algebraicOptMainProducerProofs allocaRemapSSA dfgAnalysisProps
  o2ScfgOpcodeAbsenceAlgebraic
  dfgDefs rangeAnalysisDefs irSupply venomFnScheduleRunner
  stateEquiv venomExecSemantics venomWf venomInst venomState irSupplyFreshProps
  list rich_list indexedLists pred_set cfgWf venomFnInstsProofs
  algebraicOptSsaTransport algebraicOptWfProofs algebraicOptWfSsa algebraicOptShapeProofs
  algebraicOptRangeClosureProofs algebraicOptOffsetProofs rangeEvalDefs
  algebraicOptCmpCoherenceProofs algebraicOptMainPhiProofs execEquivParamProps
  runInstsExecBlockProps algebraicOptCmpBlockProofs

(* The ranges ra are right at every state f0's run reaches: the one thing the
   fold's texts ask of them, for the pass takes them from the function before
   the offset step. *)
Overload ao_ranges_sound =
  ``\ctx f0 s0 ra.
      !n k s op w.
        ao_source_prefix ctx f0 s0 n k F s /\ eval_operand op s = SOME w ==>
        in_range (range_get_range ra s.vs_current_bb s.vs_inst_idx op) w``

(* The function after the offset step. *)
Overload ao_offset_function =
  ``\fn. fn with fn_blocks :=
      MAP (\bb. bb with bb_instructions :=
        MAP ao_handle_offset_inst bb.bb_instructions) fn.fn_blocks``

(* ===== The ranges across the offset step ===== *)

Theorem ao_offset_source_prefix:
  ao_source_prefix ctx (ao_offset_function fn) s0 n k phase s <=>
  ao_source_prefix ctx fn s0 n k phase s
Proof
  `!ctx fn s0 n k phase s.
      ao_source_prefix ctx fn s0 n k phase s ==>
      ao_source_prefix ctx (ao_offset_function fn) s0 n k phase s` by
    (ho_match_mp_tac ao_source_prefix_ind >>
     conj_tac >- simp[ao_source_prefix_rules] >>
     rpt conj_tac >> rpt gen_tac >> strip_tac
     >- (qspecl_then [`ctx`, `ao_offset_function fn`, `s0`, `n`, `k`, `s`,
           `bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions`, `p`]
           mp_tac (cj 2 ao_source_prefix_rules) >>
         simp[ao_offset_lookup_block, ao_offset_eval_phis, ao_offset_phi_prefix])
     >- (irule (cj 3 ao_source_prefix_rules) >> simp[] >>
         qexistsl_tac [`bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions`,
                       `ao_handle_offset_inst inst`] >>
         simp[ao_offset_lookup_block, ao_offset_get_instruction, ao_offset_step,
              ao_handle_offset_inst_shape]) >>
     irule (cj 4 ao_source_prefix_rules) >> simp[] >>
     qexistsl_tac [`bb with bb_instructions := MAP ao_handle_offset_inst bb.bb_instructions`,
                   `ao_handle_offset_inst inst`, `s`] >>
     simp[ao_offset_lookup_block, ao_offset_get_instruction, ao_offset_step,
          ao_handle_offset_inst_shape]) >>
  `!ctx g s0 n k phase s.
      ao_source_prefix ctx g s0 n k phase s ==>
      !fn. g = ao_offset_function fn ==> ao_source_prefix ctx fn s0 n k phase s` by
    (ho_match_mp_tac ao_source_prefix_ind >>
     conj_tac >- (rpt strip_tac >> simp[ao_source_prefix_rules]) >>
     rpt conj_tac >> rpt gen_tac >> rpt strip_tac >>
     gvs[ao_offset_lookup_block, ao_offset_eval_phis, ao_offset_phi_prefix,
         ao_offset_get_instruction, ao_offset_step, ao_handle_offset_inst_shape,
         optionTheory.OPTION_MAP_EQ_SOME] >>
     metis_tac[ao_source_prefix_rules]) >>
  metis_tac[]
QED

Theorem ao_offset_ranges_sound:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE /\
  fn_entry_label fn = SOME s0.vs_current_bb /\
  (!i x. MEM i (fn_insts fn) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) ==>
  ao_ranges_sound ctx (ao_offset_function fn) s0 (range_analyze fn)
Proof
  simp[ao_offset_source_prefix] >> rpt strip_tac >>
  drule_all ao_source_prefix_operand_range_sound >> simp[]
QED

(* ===== Places and puts as lists ===== *)

Theorem ao_places_ids:
  MAP (SND o SND) (ao_places fn) = MAP (\i. i.inst_id) (fn_insts fn)
Proof
  simp[ao_places_def,fn_insts_def,fn_insts_blocks_flat,MAP_FLAT,MAP_MAP_o,
       combinTheory.o_DEF] >> simp[ETA_AX,MAPi_EQ_MAP]
QED

Theorem ao_places_member:
  MEM (lbl,idx,id) (ao_places fn) ==>
  ?bb i. MEM bb fn.fn_blocks /\ bb.bb_label = lbl /\
         get_instruction bb idx = SOME i /\ i.inst_id = id
Proof
  simp[ao_places_def,MEM_FLAT,MEM_MAP,MEM_MAPi,get_instruction_def] >>
  rpt strip_tac >> gvs[MEM_MAPi] >> metis_tac[]
QED

Theorem ao_place_id_not_ahead:
  fn_inst_ids_distinct fn /\ ao_places fn = visited ++ p::rest ==>
  ~MEM (SND (SND p)) (MAP (SND o SND) rest)
Proof
  strip_tac >>
  drule venomInstIdsPropsTheory.fn_inst_ids_distinct_all_distinct >>
  simp[GSYM ao_places_ids] >>
  qpat_assum `ao_places fn = _` (fn th => ONCE_REWRITE_TAC[th]) >>
  simp[MAP_APPEND,ALL_DISTINCT_APPEND]
QED

(* In a block cut into chunks a put touches one chunk. *)
Theorem ao_put_chunk:
  ALL_DISTINCT (MAP (\i. i.inst_id) (FLAT cs)) /\ m < LENGTH cs /\
  EL m cs = pre ++ [i] ++ post ==>
  FLAT (MAP (\j. if j.inst_id = i.inst_id then out else [j]) (FLAT cs)) =
    FLAT (LUPDATE (pre ++ out ++ post) m cs)
Proof
  strip_tac >>
  qabbrev_tac `head = TAKE m cs` >>
  qabbrev_tac `tail = DROP (SUC m) cs` >>
  `cs = head ++ (pre ++ [i] ++ post)::tail` by
    (qspecl_then [`m`, `cs`] mp_tac rich_listTheory.DROP_CONS_EL >>
     simp[Abbr `head`, Abbr `tail`] >>
     disch_then (fn drop =>
       CONV_TAC (LAND_CONV (REWR_CONV (GSYM (Q.SPECL [`m`, `cs`] TAKE_DROP)))) >>
       REWRITE_TAC[drop, GSYM APPEND_ASSOC, APPEND])) >>
  `LENGTH head = m` by simp[Abbr `head`] >>
  qpat_x_assum `cs = _` SUBST_ALL_TAC >>
  `!xs. ~MEM i.inst_id (MAP (\j. j.inst_id) xs) ==>
    FLAT (MAP (\j. if j.inst_id = i.inst_id then out else [j]) xs) = xs` by
    (Induct >> simp[]) >>
  fs[MAP_APPEND, ALL_DISTINCT_APPEND] >>
  qspecl_then [`head`, `(pre ++ [i] ++ post)::tail`, `m`, `pre ++ out ++ post`]
    mp_tac rich_listTheory.LUPDATE_APPEND2 >>
  simp[LUPDATE_def, MAP_APPEND]
QED

Theorem ao_put_insts:
  fn_inst_ids_distinct g /\ fn_insts g = front ++ [i] ++ back ==>
  fn_insts (ao_put i.inst_id out g) = front ++ out ++ back
Proof
  strip_tac >>
  `FLAT (MAP (\j. if j.inst_id = i.inst_id then out else [j]) (fn_insts g)) =
    front ++ out ++ back` by
    (mp_tac (Q.INST [`cs` |-> `[fn_insts g]`, `m` |-> `0`, `pre` |-> `front`,
       `post` |-> `back`] ao_put_chunk) >>
     fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt, LUPDATE_def]) >>
  qpat_x_assum `FLAT (MAP _ (fn_insts g)) = _` (SUBST1_TAC o SYM) >>
  qpat_x_assum `fn_insts g = _` kall_tac >>
  simp[ao_put_def, fn_insts_def, fn_insts_blocks_flat, MAP_MAP_o,
       combinTheory.o_DEF, MAP_FLAT, rich_listTheory.FLAT_FLAT]
QED

Theorem ao_put_member:
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\ MEM j out ==>
  MEM j (fn_insts (ao_put id out g))
Proof
  strip_tac >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> strip_tac >>
  fs[ao_put_def, fn_insts_def, fn_insts_blocks_flat,
     MAP_MAP_o, combinTheory.o_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  metis_tac[]
QED

Theorem ao_put_labels:
  fn_labels (ao_put id out g) = fn_labels g /\
  fn_entry_label (ao_put id out g) = fn_entry_label g
Proof
  Cases_on `g.fn_blocks` >>
  simp[ao_put_def, fn_labels_def, fn_entry_label_def, entry_block_def,
       MAP_MAP_o, combinTheory.o_DEF]
QED

Theorem ao_put_covers:
  ir_supply_covers_fn supply g /\
  EVERY (\j. MEM j.inst_id supply.irs_used_inst_ids /\
             j.inst_id < supply.irs_next_inst /\
             set (inst_ir_vars j) SUBSET set supply.irs_used_vars /\
             set (inst_ir_labels j) SUBSET set supply.irs_used_labels) out ==>
  ir_supply_covers_fn supply (ao_put id out g)
Proof
  simp[ir_supply_covers_fn_def, list_subset_def,
       fn_ir_inst_ids_def, fn_ir_vars_def, fn_ir_labels_def,
       block_ir_inst_ids_def, block_ir_vars_def, block_ir_labels_def,
       ao_put_def, MAP_MAP_o, combinTheory.o_DEF] >>
  simp[MEM_FLAT, MEM_MAP, EVERY_MEM, SUBSET_DEF, PULL_EXISTS] >>
  rpt strip_tac >>
  gvs[block_ir_inst_ids_def, block_ir_vars_def, block_ir_labels_def,
      MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  Cases_on `i.inst_id = id` >> fs[] >> metis_tac[]
QED

(* Its ids are distinct by ao_put_ids_distinct. *)
Theorem ao_put_distinct:
  fn_inst_ids_distinct g /\ ssa_form g /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply g /\
  ao_alloc_fresh supply = (fr,supply') /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  ao_rewrite_layout i fr out ==>
  ssa_form (ao_put id out g)
Proof
  strip_tac >> drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  drule venomInstTheory.FIND_MEM >> rewrite_tac[MEM_SPLIT] >> strip_tac >>
  mp_tac (Q.INST [`front` |-> `l1`, `back` |-> `l2`] ao_put_insts) >>
  asm_simp_tac (srw_ss()) [APPEND] >> strip_tac >>
  drule algebraicOptSupplyProofsTheory.ao_initial_output_coverage >> strip_tac >>
  drule_all algebraicOptSupplyProofsTheory.ao_alloc_fresh_contract >> strip_tac >>
  `fr "not" = fr "inner"` by
    (drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_tags >>
     disch_then (qspec_then `"not"` mp_tac) >> simp[]) >>
  qabbrev_tac `pre = FLAT (MAP (\j. j.inst_outputs) l1)` >>
  qabbrev_tac `post = FLAT (MAP (\j. j.inst_outputs) l2)` >>
  `ALL_DISTINCT (pre ++ i.inst_outputs ++ post) /\
   set (pre ++ i.inst_outputs ++ post) SUBSET set supply.irs_used_vars` by
    (qpat_x_assum `set (FLAT (MAP _ (fn_insts g))) SUBSET _` mp_tac >>
     fs[ssa_form_def, Abbr `pre`, Abbr `post`, FLAT_APPEND]) >>
  `ALL_DISTINCT (FLAT (MAP (\j. j.inst_outputs) out))` by
    (irule ao_rewrite_layout_distinct_outputs >> qexistsl_tac [`fr`, `i`] >>
     fs[ALL_DISTINCT_APPEND, SUBSET_DEF] >> metis_tac[]) >>
  drule ao_rewrite_layout_outputs >> strip_tac >>
  qpat_assum `i.inst_id = id` (SUBST1_TAC o SYM) >>
  simp[ssa_form_def, FLAT_APPEND, GSYM (Abbr `pre`), GSYM (Abbr `post`)] >>
  fs[ALL_DISTINCT_APPEND, SUBSET_DEF] >> metis_tac[]
QED

(* ===== The invariant ===== *)

(* What g holds at a place still to visit, i being f0's instruction there: i
   or, if i is the one use of a comparator already visited, what that visit
   made of it.  The one use need not be ahead of the walk: it can stand in a
   block already passed.  ao_place_inv asks this of the places still to visit
   only. *)
Definition ao_waiting_def:
  ao_waiting f0 moved i chunk <=>
    chunk = [i] \/
    (?v. v IN moved /\ i.inst_opcode = ISZERO /\ i.inst_operands = [Var v] /\
         chunk = [i with inst_opcode := ASSIGN]) \/
    (?v t iz. v IN moved /\ i.inst_opcode = ASSERT /\
         i.inst_operands = [Var v] /\
         iz.inst_opcode = ISZERO /\ iz.inst_operands = [Var v] /\
         iz.inst_outputs = [t] /\ ~MEM t (fn_ir_vars f0) /\
         chunk = [iz; i with inst_operands := [Var t]])
End

(* moved: the variables whose value the fold has changed.
   rest: the places of f0 still to visit. *)
Definition ao_fold_shape_def:
  ao_fold_shape f0 s0 moved rest g supply <=>
    (* the function carried *)
    fn_entry_label g = SOME s0.vs_current_bb /\
    s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE /\
    (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
       lookup_var x s0 = NONE) /\
    ir_supply_inst_ok supply /\ ir_supply_covers_fn supply g /\
    ir_supply_covers_fn supply f0 /\
    EVERY o2_label_positions_ok (fn_insts f0) /\
    fn_inst_ids_distinct f0 /\
    (?visited. ao_places f0 = visited ++ rest) /\
    LIST_REL (\b0 b. b.bb_label = b0.bb_label) f0.fn_blocks g.fn_blocks /\
    (* every ISZERO of f0 is still there, as it was or as a copy *)
    (!i. MEM i (fn_insts f0) /\ i.inst_opcode = ISZERO ==>
       ?j. MEM j (fn_insts g) /\ j.inst_id = i.inst_id /\
           j.inst_outputs = i.inst_outputs /\
           DISJOINT (set j.inst_outputs) moved /\
           (j.inst_opcode = ISZERO /\ j.inst_operands = i.inst_operands \/
            j.inst_opcode = ASSIGN)) /\
    (* no use of a changed variable looks up a range *)
    (!i v. MEM i (fn_insts g) /\ v IN moved /\ MEM (Var v) i.inst_operands ==>
       is_truthy_inst i.inst_opcode \/ i.inst_opcode = ASSIGN)
End

(* ===== Each place against f0 ===== *)

(* The value a of x in f0's run against its value b in g's: b is a's ISZERO
   where x is flipped, zero exactly when a is where x is truthy, and a
   elsewhere. *)
Definition ao_value_rel_def:
  ao_value_rel truthy flipped x a b <=>
    if x IN flipped then
      b = OPTION_MAP (\u:bytes32. if u = 0w then 1w:bytes32 else 0w) a
    else ao_main_lookup (x NOTIN truthy) a b
End

(* t is s but for its variables and its index in the block. *)
Definition ao_same_frame_def:
  ao_same_frame s t <=> state_equiv UNIV s (t with vs_inst_idx := s.vs_inst_idx)
End

(* chunk does in g what the instruction i of f0's block bb does in f0.  s is a
   state f0's run reaches at i, whose step is no error, and t agrees with it on
   what chunk reads of f0's variables.  The instruction of g with i's id, the
   one a visit finds, stands in chunk.  An inserted instruction writes a name
   f0 has not; its value is read in its own chunk only, for the clause speaks
   of no other name chunk reads.
   The operand clause has the form expansion_def_dominates_uses asks, but for
   its fn_reachable, which all_reachable f0 gives.  The terminator clause is
   the PHI clause's twin.  The last two before the runs are what
   ao_opt_producer reads of a definition in g. *)
Definition ao_place_def:
  ao_place ctx f0 s0 R bb i chunk <=>
    EVERY inst_wf chunk /\
    EVERY (\j. j.inst_opcode = PHI <=> i.inst_opcode = PHI) chunk /\
    (i.inst_opcode = PHI ==> LENGTH chunk = 1) /\
    EVERY (\j. is_terminator j.inst_opcode <=> is_terminator i.inst_opcode)
      chunk /\
    (is_terminator i.inst_opcode ==>
       LENGTH chunk = 1 /\ get_successors (HD chunk) = get_successors i) /\
    (?j. MEM j chunk /\ j.inst_id = i.inst_id /\
         j.inst_outputs = i.inst_outputs) /\
    (!j x. MEM j chunk /\ MEM x j.inst_outputs ==>
       MEM x i.inst_outputs \/ ~MEM x (fn_ir_vars f0)) /\
    (!m. m < LENGTH chunk ==>
       if (EL m chunk).inst_opcode = PHI then
         phi_edge_uses_wf f0 bb (EL m chunk)
       else
         !v. MEM (Var v) (EL m chunk).inst_operands ==>
           def_available_at f0 bb (SOME i) v \/
           ?h. h < m /\ MEM v (EL h chunk).inst_outputs) /\
    (!j. MEM j chunk /\ j.inst_opcode = ADDRESS ==>
       i.inst_opcode = ADDRESS) /\
    (!j w x. MEM j chunk /\ j.inst_opcode = SIGNEXTEND /\
             j.inst_operands = [Lit w; x] ==>
       i.inst_opcode = SIGNEXTEND /\ ?y. i.inst_operands = [Lit w; y]) /\
    !n k s t.
      lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
      ao_same_frame s t /\
      (!j x. MEM j chunk /\ MEM (Var x) j.inst_operands /\
             MEM x (fn_ir_vars f0) ==>
         R x (lookup_var x s) (lookup_var x t)) ==>
      (ao_source_prefix ctx f0 s0 n k F s /\
       get_instruction bb s.vs_inst_idx = SOME i /\
       (!e. step_inst k ctx i s <> Error e) ==>
       lift_result
         (\s' t'. ao_same_frame s' t' /\
            !x. MEM x i.inst_outputs ==>
              R x (lookup_var x s') (lookup_var x t'))
         (execution_equiv UNIV) (execution_equiv UNIV)
         (step_inst k ctx i s) (ao_cmp_exec_chunk k ctx chunk t)) /\
      (!p out u.
         i.inst_opcode = PHI /\ ao_source_prefix ctx f0 s0 n k T s /\
         eval_phis s bb.bb_instructions = OK p /\
         eval_one_phi s i = SOME (out,u) ==>
         ?v. eval_one_phi t (HD chunk) = SOME (out,v) /\
             R out (SOME u) (SOME v))
End

(* The ranges are f0's own, read at f0's own states, so no clause carries
   them. *)
Definition ao_place_inv_def:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply <=>
    fn_entry_label f0 = SOME s0.vs_current_bb /\
    ao_fold_shape f0 s0 (truthy UNION flipped) rest g supply /\
    fn_inst_ids_distinct g /\ ssa_form g /\
    (* a flipped variable is the output of a comparator already visited *)
    (!x. x IN flipped ==>
       ?i. MEM i (fn_insts f0) /\ MEM x i.inst_outputs /\
           ~MEM i.inst_id (MAP (SND o SND) rest)) /\
    (* the root of a chain still live in g, which its first ISZERO reads, is
       zero in g's run exactly when it is in f0's *)
    (!i x. MEM i (fn_insts g) /\ i.inst_opcode = ISZERO /\
           MEM i.inst_id (MAP (\j. j.inst_id) (fn_insts f0)) /\
           MEM (Var x) i.inst_operands ==> x NOTIN flipped) /\
    (* a block of g is one chunk for each instruction of f0's; the rest is
       untouched but for the one uses of visited comparators *)
    LIST_REL (\b0 b.
      ?chunks.
        b.bb_instructions = FLAT chunks /\
        LIST_REL (\i chunk.
          ao_place ctx f0 s0 (ao_value_rel truthy flipped) b0 i chunk /\
          (MEM i.inst_id (MAP (SND o SND) rest) ==>
             ao_waiting f0 (truthy UNION flipped) i chunk))
          b0.bb_instructions chunks)
      f0.fn_blocks g.fn_blocks
End

Triviality place_chunks_map:
  !xs ys R. ALL_DISTINCT xs /\ LIST_REL R xs ys ==>
    ?f. ys = MAP f xs /\ !x. MEM x xs ==> R x (f x)
Proof
  Induct >> simp[LIST_REL_CONS1] >> rpt strip_tac >>
  first_x_assum drule_all >> strip_tac >>
  rename1 `LIST_REL R xs tail` >>
  rename1 `tail = MAP k xs` >>
  qexists_tac `\x. if x = h then h' else k x` >>
  simp[MAP_EQ_f] >> metis_tac[]
QED

Triviality place_block:
  bb_well_formed bb /\
  (!i. MEM i bb.bb_instructions ==> ao_place ctx f0 s0 R bb i (k i)) ==>
  bb_well_formed (bb with bb_instructions := FLAT (MAP k bb.bb_instructions)) /\
  bb_succs (bb with bb_instructions := FLAT (MAP k bb.bb_instructions)) = bb_succs bb
Proof
  strip_tac >> conj_tac
  >- (irule ao_expand_insts_well_formed_wide >> simp[] >>
      fs[ao_place_def, EVERY_MEM] >> metis_tac[MEM]) >>
  `bb.bb_instructions <> [] /\ is_terminator (LAST bb.bb_instructions).inst_opcode`
    by fs[bb_well_formed_def] >>
  `MEM (LAST bb.bb_instructions) bb.bb_instructions` by metis_tac[APPEND_FRONT_LAST,MEM_APPEND,MEM] >>
  first_x_assum drule >> simp[ao_place_def] >> strip_tac >>
  qspec_then `bb.bb_instructions` strip_assume_tac SNOC_CASES >> gvs[MAP_SNOC] >>
  rename1 `LENGTH (k last) = 1` >>
  Cases_on `k last` >> gvs[LENGTH_NIL, SNOC_APPEND, bb_succs_def] >>
  simp[GSYM SNOC_APPEND] >>
  Cases_on `SNOC h (FLAT (MAP k l))` >> Cases_on `SNOC last l` >>
  fs[GSYM SNOC_APPEND] >> metis_tac[LAST_SNOC]
QED

(* The three facts the readers of g's DFG ask, at any point of the fold.  Of
   them the invariant carries only distinct ids and ssa_form. *)
Theorem ao_place_inv_wf:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply ==>
  wf_function g /\ wf_ssa g /\ fn_inst_wf g
Proof
  strip_tac >>
  `ALL_DISTINCT f0.fn_blocks` by
    metis_tac[wf_function_def, fn_labels_def, ALL_DISTINCT_MAP] >>
  `fn_inst_ids_distinct f0 /\ ssa_form g /\ fn_inst_ids_distinct g` by
    fs[ao_place_inv_def, ao_fold_shape_def] >>
  qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
  drule_all place_chunks_map >> strip_tac >>
  rename1 `g.fn_blocks = MAP out f0.fn_blocks` >>
  `!bb. MEM bb f0.fn_blocks ==> (out bb).bb_label = bb.bb_label` by
    (fs[ao_fold_shape_def, LIST_REL_EL_EQN, MEM_EL] >>
     rpt strip_tac >> gvs[] >> metis_tac[EL_MAP]) >>
  `?k. !bb. MEM bb f0.fn_blocks ==>
     out bb = bb with bb_instructions := FLAT (MAP (k bb) bb.bb_instructions) /\
     !i. MEM i bb.bb_instructions ==>
       ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i (k bb i)` by
    (rw[GSYM SKOLEM_THM] >> Cases_on `MEM bb f0.fn_blocks` >> simp[] >>
     qpat_x_assum `!x. MEM x f0.fn_blocks ==> (\b0 b. _) _ _`
       (mp_tac o Q.SPEC `bb`) >> simp[] >> strip_tac >>
     `ALL_DISTINCT bb.bb_instructions` by
       metis_tac[fn_inst_ids_block_distinct, ALL_DISTINCT_MAP] >>
     drule_all place_chunks_map >> disch_then (qx_choose_then `parts` strip_assume_tac) >>
     qexists_tac `parts` >> simp[basic_block_component_equality] >> metis_tac[]) >>
  `!bb. MEM bb f0.fn_blocks ==>
     bb_well_formed (out bb) /\ bb_succs (out bb) = bb_succs bb` by
    (gen_tac >> disch_tac >> qpat_assum `!bb. _ ==> out bb = _ /\ _`
       (mp_tac o Q.SPEC `bb`) >> simp[] >> strip_tac >>
     asm_rewrite_tac[] >> metis_tac[place_block, wf_function_def]) >>
  `fn_labels g = fn_labels f0` by simp[fn_labels_def, MAP_MAP_o, MAP_EQ_f] >>
  `fn_cfg_edge g = fn_cfg_edge f0` by
    (simp[FUN_EQ_THM, fn_cfg_edge_def, MEM_MAP] >> metis_tac[]) >>
  `wf_function g` by
    (fs[wf_function_def, fn_has_entry_def, fn_succs_closed_def, MEM_MAP] >>
     metis_tac[]) >>
  simp[wf_ssa_def] >> conj_tac
  >- (irule expansion_def_dominates_uses >>
      qexistsl_tac [`\bb. MAP (k bb) bb.bb_instructions`, `f0`] >>
      simp[MAP_EQ_f] >> rpt conj_tac >> rpt gen_tac >> strip_tac >> fs[EL_MAP]
      >- (`ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb
             (EL i bb.bb_instructions) (k bb (EL i bb.bb_instructions))`
            by metis_tac[EL_MEM] >>
          qpat_x_assum `j < LENGTH _` mp_tac >> simp[EL_MAP] >> strip_tac >>
          fs[ao_place_def,all_reachable_def] >>
          qpat_x_assum `!m. m < LENGTH _ ==> if _ then _ else _`
            (qspec_then `j` mp_tac) >>
          `fn_reachable f0 bb.bb_label` by metis_tac[] >> simp[])
      >- (fs[ao_place_def] >> metis_tac[EL_MEM])) >>
  simp[fn_inst_wf_def, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
  qpat_x_assum `!bb. _ ==> out bb = _ /\ _` (qspec_then `y` mp_tac) >>
  simp[] >> strip_tac >> gvs[MEM_FLAT, MEM_MAP] >>
  qpat_x_assum `!i. MEM i _ ==> ao_place _ _ _ _ _ _ _` drule >>
  simp[ao_place_def, EVERY_MEM] >> metis_tac[]
QED

(* The ids and outputs of a function after ao_put: the one slot swapped. *)
Theorem ao_put_layout:
  fn_inst_ids_distinct g /\ fn_insts g = front ++ [i] ++ back ==>
  MAP (\i. (i.inst_id,i.inst_outputs)) (fn_insts (ao_put i.inst_id out g)) =
    MAP (\i. (i.inst_id,i.inst_outputs)) front ++
    MAP (\i. (i.inst_id,i.inst_outputs)) out ++
    MAP (\i. (i.inst_id,i.inst_outputs)) back
Proof
  strip_tac >> drule_all ao_put_insts >> simp[MAP_APPEND]
QED

(* A visit of an instruction whose opcode satisfies P keeps every place in
   step with f0. *)
Definition ao_visit_tracks_def:
  ao_visit_tracks ctx f0 s0 ra P <=>
    !truthy flipped p rest g supply g' supply'.
      wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
      ao_ranges_sound ctx f0 s0 ra /\
      ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
      (!i. MEM i (fn_insts g) /\ i.inst_id = SND (SND p) ==>
         P i.inst_opcode) /\
      ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
      ?truthy' flipped'.
        truthy SUBSET truthy' /\ flipped SUBSET flipped' /\
        ao_place_inv ctx f0 s0 truthy' flipped' rest g' supply'
End

(* What the producer arm of ao_visit assumes of an operand v whose definition
   in g is an ADDRESS, or a SIGNEXTEND by a literal.  s is a state f0's run
   reaches and t agrees with it at v; no run of g.  v is exact because its
   reader is one the shape clause on changed variables bars from them. *)
Triviality place_writer:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM j (fn_insts g) /\ MEM v j.inst_outputs /\ MEM v (fn_ir_vars f0) ==>
  ?i. MEM i (fn_insts f0) /\ MEM v i.inst_outputs /\
      (j.inst_opcode = ADDRESS ==> i.inst_opcode = ADDRESS) /\
      (!w x. j.inst_opcode = SIGNEXTEND /\ j.inst_operands = [Lit w;x] ==>
             i.inst_opcode = SIGNEXTEND /\ ?y. i.inst_operands = [Lit w;y])
Proof
  simp[ao_place_inv_def, fn_insts_def, unitShapeDefsTheory.MEM_fn_insts_blocks_iff] >>
  strip_tac >>
  qpat_x_assum `LIST_REL _ _ _` mp_tac >>
  simp[LIST_REL_EL_EQN] >> strip_tac >>
  qpat_x_assum `MEM _ g.fn_blocks` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >> first_x_assum drule >> simp[LIST_REL_EL_EQN] >> strip_tac >>
  gvs[MEM_FLAT] >>
  qpat_x_assum `MEM (_:instruction list) _` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  gvs[] >> first_x_assum drule >> simp[ao_place_def] >> strip_tac >>
  metis_tac[EL_MEM]
QED

Theorem ao_place_producer_value:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM reader (fn_insts g) /\ MEM (Var v) reader.inst_operands /\
  (reader.inst_opcode = BALANCE \/ reader.inst_opcode = SIGNEXTEND) /\
  MEM v (fn_ir_vars f0) /\
  dfg_get_def (dfg_build_function g) v = SOME producer /\
  ao_source_prefix ctx f0 s0 n k F s /\ ao_same_frame s t /\
  ao_value_rel truthy flipped v (lookup_var v s) (lookup_var v t) /\
  lookup_var v t = SOME value ==>
  (producer.inst_opcode = ADDRESS ==>
     value = w2w t.vs_call_ctx.cc_address) /\
  (!inner x outer.
     producer.inst_opcode = SIGNEXTEND /\
     producer.inst_operands = [Lit inner; x] /\ inner <=+ outer ==>
     sign_extend outer value = value)
Proof
  strip_tac >>
  `v NOTIN truthy UNION flipped` by
    (fs[ao_place_inv_def, ao_fold_shape_def] >>
     strip_tac >> res_tac >> gvs[is_truthy_inst_def]) >>
  `lookup_var v s = SOME value` by fs[ao_value_rel_def, ao_main_lookup_def] >>
  drule ao_source_prefix_has_trace >> strip_tac >>
  `!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
         lookup_var x (SND (SND (HD trace))) = NONE` by
    (fs[ao_place_inv_def, ao_fold_shape_def] >> first_assum ACCEPT_TAC) >>
  drule dfg_build_function_correct >> strip_tac >>
  drule_all place_writer >> strip_tac >>
  drule_all dfg_build_function_defs_complete >> strip_tac >>
  `dfg_get_def (dfg_build_function f0) v = SOME i` by
    metis_tac[dfg_build_function_correct, allocaRemapSSATheory.ssa_unique_output, wf_ssa_def] >>
  `s.vs_call_ctx = t.vs_call_ctx` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
  metis_tac[ao_source_address_value, ao_source_signextend_absorbed]
QED

(* The value of what the resolve puts for the operand x of f0's instruction i,
   in f0's run only: a's where i is not truthy, zero exactly when a is where
   it is.  s is where i reads x: at i, or for a PHI at the entry of its block,
   x the operand the edge selects.  dfg is any, for ao_live_targets only drops
   chains.  The clause on s0 is ao_fold_shape's. *)
Theorem ao_resolve_value:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  s0.vs_prev_bb = NONE /\
  (!j z. MEM j (fn_insts f0) /\ MEM z j.inst_outputs ==>
     lookup_var z s0 = NONE) /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  (i.inst_opcode <> PHI /\ ao_source_prefix ctx f0 s0 n k F s /\
   get_instruction bb s.vs_inst_idx = SOME i /\
   MEM (Var x) i.inst_operands \/
   i.inst_opcode = PHI /\ ao_source_prefix ctx f0 s0 n k T s /\
   MEM i bb.bb_instructions /\ s.vs_prev_bb = SOME pred /\
   resolve_phi pred i.inst_operands = SOME (Var x)) /\
  lookup_var x s = SOME a /\
  ao_resolve_iszero_op
    (ao_live_targets dfg (ao_compute_fn_iszero_targets f0))
    i.inst_opcode (Var x) = op ==>
  ?b. eval_operand op s = SOME b /\
      (if is_truthy_inst i.inst_opcode then (b = 0w <=> a = 0w) else b = a)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM bb f0.fn_blocks` by metis_tac[lookup_block_MEM] >>
  Cases_on `ALOOKUP (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) x`
  >- gvs[ao_resolve_iszero_op_def,eval_operand_def] >>
  rename1 `ALOOKUP (ao_live_targets _ _) x = SOME ch` >>
  `ALOOKUP (ao_compute_fn_iszero_targets f0) x = SOME ch` by
    (irule alookup_filter_distinct >> fs[ao_live_targets_def] >>
     metis_tac[ao_compute_fn_iszero_targets_distinct,wf_ssa_def]) >>
  `eval_operand (Var x) s = SOME a` by simp[eval_operand_def] >>
  `?ws. LENGTH ws = LENGTH ch /\ ao_word_chain ws /\ LAST ws = a /\
     !j. j < LENGTH ch ==> eval_operand (EL j ch) s = SOME (EL j ws)` by
    (Cases_on `i.inst_opcode = PHI` >> gvs[] >>
     drule ao_source_prefix_has_trace >> strip_tac >>
     `!j z. MEM j (fn_insts f0) /\ MEM z j.inst_outputs ==>
        lookup_var z (SND (SND (HD trace))) = NONE` by (simp[] >> metis_tac[])
     >- (`2 <= LENGTH trace` by (Cases_on `trace` >> gvs[] >> Cases_on `t` >> gvs[]) >>
         drule_all ao_source_selected_phi_computed_chain_values >> metis_tac[]) >>
     `def_available_at f0 bb (SOME i) x` by
       (fs[wf_ssa_def,def_dominates_uses_def] >>
        `MEM i bb.bb_instructions` by
          (fs[get_instruction_def,AllCaseEqs()] >> metis_tac[MEM_EL]) >> metis_tac[]) >>
     drule_all (Q.INST [`use_opt` |-> `SOME i`] ao_source_computed_chain_values |> SIMP_RULE (srw_ss()) []) >> metis_tac[]) >>
  gvs[ao_resolve_iszero_op_def,is_truthy_inst_def] >>
  rpt (IF_CASES_TAC >> fs[]) >>
  FIRST [irule ao_word_chain_keep_truth,irule ao_word_chain_keep_exact] >> simp[]
QED

(* ===== Resolving over the live chains ===== *)

(* The three facts a resolved instruction needs, at the chains a visit still
   finds usable.  dfg is any: ao_live_targets only drops chains. *)
Theorem ao_live_resolved_available:
  wf_function fn /\ wf_ssa fn /\
  (!v. op = Var v ==> def_available_at fn bb use_opt v) /\
  ao_resolve_iszero_op
    (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) opc op = Var z ==>
  def_available_at fn bb use_opt z
Proof
  Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP (ao_live_targets _ _) v` >>
  Cases_on `ALOOKUP (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) v` >> simp[] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  `ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME x` by
    (irule alookup_filter_distinct >> fs[ao_live_targets_def] >>
     metis_tac[ao_compute_fn_iszero_targets_distinct, wf_ssa_def]) >>
  fs[ao_compute_fn_iszero_targets_def] >>
  drule ao_compute_iszero_targets_witnesses >> strip_tac >>
  irule ao_chain_available >> simp[] >> qexists_tac `x` >> simp[] >> metis_tac[EL_MEM]
QED

Theorem ao_live_resolved_wf:
  inst_wf inst ==>
  inst_wf
    (ao_resolve_iszero_inst
       (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) inst)
Proof
  qabbrev_tac `live = ao_live_targets dfg (ao_compute_fn_iszero_targets fn)` >>
  `!v. ?z. ao_resolve_iszero_op live PHI (Var v) = Var z` by
    (gen_tac >> simp[ao_resolve_iszero_op_def] >>
     Cases_on `ALOOKUP live v` >> simp[] >> rename1 `ALOOKUP live v = SOME (chn:operand list)` >>
     IF_CASES_TAC >> simp[] >>
     qpat_x_assum `ALOOKUP live v = _` (mp_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
     simp[Abbr `live`, ao_live_targets_def, MEM_FILTER] >> strip_tac >>
     qabbrev_tac `idx = 2 - (LENGTH chn - 1) MOD 2` >>
     `(LENGTH chn - 1) MOD 2 < 2` by simp[] >>
     `0 < idx /\ idx < LENGTH chn` by (unabbrev_all_tac >> decide_tac) >>
     Cases_on `chn` >> Cases_on `idx` >> fs[EVERY_EL] >>
     rename1 `?z. EL n ops = Var z` >> qpat_x_assum `!k. k < LENGTH ops ==> _` (qspec_then `n` mp_tac) >>
     simp[] >> Cases_on `EL n ops` >> simp[]) >>
  `!ops. phi_well_formed ops ==> phi_well_formed (MAP (ao_resolve_iszero_op live PHI) ops)` by
    (recInduct phi_well_formed_ind >> simp[phi_well_formed_def] >> rpt strip_tac >>
     qpat_x_assum `!v. ?z. _` (qspec_then `v` strip_assume_tac) >>
     asm_simp_tac bool_ss [Once ao_resolve_iszero_op_def, operand_case_def, phi_well_formed_def]) >>
  `!ops opc. EVERY (\op. IS_SOME (get_label op)) ops ==>
     MAP (ao_resolve_iszero_op live opc) ops = ops` by
    (Induct >> simp[] >> Cases >> simp[get_label_def, ao_resolve_iszero_op_def]) >>
  Cases_on `inst.inst_opcode = DRET` >-
    (simp[inst_wf_def, ao_resolve_iszero_inst_fields, optionTheory.IS_SOME_EXISTS] >>
     metis_tac[algebraicOptMainResidualProofsTheory.ao_resolve_dret_shape]) >>
  simp_tac (srw_ss()) [inst_wf_def, ao_resolve_iszero_inst_def] >> Cases_on `inst.inst_opcode` >> fs[] >>
  rpt strip_tac >> fs[ao_resolve_iszero_op_def] >> metis_tac[]
QED

(* Two clauses of ao_place for what the transform emits, at any opcode: the
   owner is among it, and an operand is available at i or written before. *)
Theorem ao_transform_inst_owner:
  ao_alloc_fresh supply = (fr,supply') ==>
  ?j. MEM j (ao_transform_inst dfg ra lbl idx live fr i) /\
      j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs
Proof
  strip_tac >>
  `fr "xor" = fr "not"` by gvs[ao_alloc_fresh_def, AllCaseEqs()] >>
  qabbrev_tac `out = ao_transform_inst dfg ra lbl idx live fr i` >>
  `ao_rewrite_layout i fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
  `MEM (i.inst_id,i.inst_outputs) (MAP (\j. (j.inst_id,j.inst_outputs)) out)` by
    (qpat_x_assum `ao_rewrite_layout _ _ _` mp_tac >>
     pure_rewrite_tac [ao_rewrite_layout_def] >> strip_tac >>
     qpat_x_assum `MAP _ out = _` SUBST1_TAC >> simp[]) >>
  pop_assum mp_tac >> simp[MEM_MAP] >> metis_tac[]
QED

Theorem ao_transform_inst_available:
  wf_function f0 /\ wf_ssa f0 /\
  MEM bb f0.fn_blocks /\ get_instruction bb idx = SOME i /\
  i.inst_opcode <> PHI /\
  live = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) /\
  chunk = ao_transform_inst dfg ra lbl idx live fr i ==>
  !m. m < LENGTH chunk ==>
    if (EL m chunk).inst_opcode = PHI then
      phi_edge_uses_wf f0 bb (EL m chunk)
    else
      !v. MEM (Var v) (EL m chunk).inst_operands ==>
        def_available_at f0 bb (SOME i) v \/
        ?h. h < m /\ MEM v (EL h chunk).inst_outputs
Proof
  strip_tac >>
  `MEM i bb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `!v. MEM (Var v) (ao_resolve_iszero_inst live i).inst_operands ==>
       def_available_at f0 bb (SOME i) v` by
    (simp_tac (srw_ss()) [ao_resolve_iszero_inst_def, MEM_MAP, PULL_EXISTS] >>
     rpt strip_tac >> irule ao_live_resolved_available >> simp[] >>
     qexistsl_tac [`dfg0`, `y`, `i.inst_opcode`] >>
     fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  rpt strip_tac >>
  `(EL m chunk).inst_opcode <> PHI` by
    (mp_tac (Q.INST [`inst` |-> `i`, `targets` |-> `live`]
       algebraicOptMainShapeProofsTheory.ao_transform_inst_phis) >>
     simp[FILTER_EQ_NIL, EVERY_MEM] >> metis_tac[EL_MEM]) >>
  simp_tac bool_ss [ASSUME ``(EL m chunk).inst_opcode <> PHI``] >> rpt strip_tac >>
  qpat_x_assum `chunk = _` SUBST_ALL_TAC >>
  drule_all algebraicOptChunkDominanceTheory.ao_transform_inst_chunk_use >>
  metis_tac[]
QED

Theorem ao_live_resolved_phi_edges:
  wf_function fn /\ wf_ssa fn /\ inst.inst_opcode = PHI /\
  phi_edge_uses_wf fn bb inst ==>
  phi_edge_uses_wf fn bb
    (ao_resolve_iszero_inst
       (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) inst)
Proof
  strip_tac >>
  qabbrev_tac `r = ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) PHI` >>
  `!l. r (Label l) = Label l` by simp[Abbr `r`, ao_resolve_iszero_op_def] >>
  `!v. ?z. r (Var v) = Var z` by
    (gen_tac >>
     mp_tac (Q.INST [`inst` |-> `inst with <|inst_operands := [Label bb.bb_label; Var v]; inst_outputs := [v]|>`]
       ao_live_resolved_wf) >>
     simp[inst_wf_def, ao_resolve_iszero_inst_def, phi_well_formed_def, GSYM (Abbr `r`)] >>
     Cases_on `ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) PHI (Var v)` >>
     simp[phi_well_formed_def]) >>
  `!ops. phi_well_formed ops ==> phi_well_formed (MAP r ops) /\
     MAP FST (phi_pairs (MAP r ops)) = MAP FST (phi_pairs ops) /\
     !pred z. MEM (pred,z) (phi_pairs (MAP r ops)) ==>
        ?v. MEM (pred,v) (phi_pairs ops) /\ r (Var v) = Var z` by
    (recInduct phi_well_formed_ind >> simp[phi_well_formed_def, phi_pairs_def] >> rpt strip_tac >>
     qpat_assum `!v. ?z. r (Var v) = Var z` (qspec_then `v` strip_assume_tac) >>
     fs[phi_well_formed_def, phi_pairs_def] >> metis_tac[]) >>
  qpat_x_assum `phi_edge_uses_wf _ _ _` (strip_assume_tac o REWRITE_RULE [phi_edge_uses_wf_def]) >>
  qpat_x_assum `!ops. phi_well_formed ops ==> _` drule >> strip_tac >>
  simp[phi_edge_uses_wf_def, ao_resolve_iszero_inst_def, GSYM (Abbr `r`)] >> conj_tac
  >- (gen_tac >> qpat_x_assum `!pred. _ <=> _` (qspec_then `pred` mp_tac) >>
      metis_tac[MEM_MAP]) >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> first_x_assum drule >> strip_tac >>
  qexists_tac `pred_bb` >> simp[] >> conj_tac >- metis_tac[pairTheory.FST] >>
  irule ao_live_resolved_available >> simp[] >>
  rename1 `ao_resolve_iszero_op _ PHI (Var src) = Var z` >>
  qexistsl_tac [`dfg`, `Var src`, `PHI`] >> simp[]
QED

Theorem ao_transform_inst_comparator_wf:
  inst_wf i /\ is_comparator i.inst_opcode ==>
  EVERY inst_wf (ao_transform_inst dfg ra lbl idx live fr i)
Proof
  strip_tac >>
  `LENGTH i.inst_operands = 2 /\ LENGTH i.inst_outputs = 1` by
    (Cases_on `i.inst_opcode` >> fs[is_comparator_def, inst_wf_def]) >>
  qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `LENGTH r.inst_outputs = 1 /\ is_comparator r.inst_opcode /\
    LENGTH p.inst_outputs = 1 /\ LENGTH p.inst_operands = 2 /\ is_comparator p.inst_opcode` by
    simp[Abbr `p`, Abbr `r`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  `r.inst_outputs <> [] /\ p.inst_outputs <> []` by (PURE_REWRITE_TAC [GSYM LENGTH_NIL] >> asm_simp_tac bool_ss [DECIDE ``(1:num) <> 0``]) >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM /\
    ao_opt_producer dfg r = NONE /\ ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
    (fs[is_comparator_def] >> rpt (first_x_assum DISJ_CASES_TAC) >> simp[ao_opt_producer_def, ao_peephole_inst_def]) >>
  simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (p = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  asm_simp_tac (srw_ss()) [LET_THM] >>
  `?a b. p.inst_operands = [a;b]` by
    (Cases_on `p.inst_operands` >> fs[] >> Cases_on `t` >> fs[]) >>
  simp[ao_opt_comparator_def] >> Cases_on `a = b` >>
  simp[ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape] >>
  Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
    (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >>
  simp[ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
  pairarg_tac >> simp[] >>
  rpt (IF_CASES_TAC >> simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def,
     ao_post_flip_result_def, inst_wf_def, ao_post_flip_inst_shape]) >>
  Cases_on `p.inst_opcode` >> fs[is_comparator_def]
QED

(* ===== The invariant: start, supply, outputs ===== *)

Triviality initial_place_step:
  inst_wf i /\ i.inst_opcode <> PHI /\ ao_same_frame s t /\
  (!x. MEM (Var x) i.inst_operands ==>
       lookup_var x s = lookup_var x t /\ ~MEM x i.inst_outputs) ==>
  lift_result (\a b. ao_same_frame a b /\
      !x. MEM x i.inst_outputs ==> lookup_var x a = lookup_var x b)
    (execution_equiv UNIV) (execution_equiv UNIV)
    (step_inst k ctx i s) (ao_cmp_exec_chunk k ctx [i] t)
Proof
  strip_tac >>
  qabbrev_tac `v = t with vs_inst_idx := s.vs_inst_idx` >>
  qabbrev_tac `u = v with vs_vars := DRESTRICT v.vs_vars (COMPL (set i.inst_outputs))` >>
  qabbrev_tac `R = \a b. state_equiv UNIV a b /\
    !x. MEM x i.inst_outputs /\ lookup_var x b <> NONE ==> lookup_var x a = lookup_var x b` >>
  `execEquivParamDefs$valid_state_rel R (execution_equiv UNIV)` by
    (simp_tac bool_ss [Abbr `R`] >>
     mp_tac (Q.SPEC `UNIV` execEquivParamPropsTheory.state_equiv_execution_equiv_valid_state_rel) >>
     simp_tac bool_ss [execEquivParamDefsTheory.valid_state_rel_def] >>
     strip_tac >> rpt conj_tac >> rpt strip_tac
     >- (rename1 `lookup_var y (update_var x w b) <> NONE` >>
         qpat_x_assum `lookup_var _ (update_var _ _ _) <> NONE` mp_tac >>
         simp[lookup_var_def,update_var_def,finite_mapTheory.FLOOKUP_UPDATE] >>
         IF_CASES_TAC >> simp[] >> strip_tac >>
         qpat_x_assum `!x. MEM x i.inst_outputs /\ _ ==> _` (qspec_then `y` mp_tac) >>
         simp[lookup_var_def])
     >- (qpat_assum `!s1 s2 t1 t2. _ ==> state_equiv UNIV t1 t2` irule >> metis_tac[])
     >- (qpat_x_assum `lookup_var _ _ <> NONE` mp_tac >>
         simp[lookup_var_def] >> metis_tac[lookup_var_def])
     >- (qpat_assum `!s1 s2 t1 t2. _ ==> execution_equiv UNIV t1 t2` irule >> metis_tac[])) >>
  `R s u /\ R v u` by
    (fs[Abbr `R`,Abbr `u`,Abbr `v`,ao_same_frame_def,state_equiv_frame,
        stateFrameTheory.state_frame_def,lookup_var_def,finite_mapTheory.FLOOKUP_DRESTRICT] >>
     rpt strip_tac >> Cases_on `MEM x i.inst_outputs` >> fs[]) >>
  `!x. MEM (Var x) i.inst_operands ==>
       lookup_var x s = lookup_var x u /\ lookup_var x v = lookup_var x u` by
    (rpt strip_tac >> fs[Abbr `u`,Abbr `v`,lookup_var_def,finite_mapTheory.FLOOKUP_DRESTRICT]) >>
  `!a. R a u /\ (!x. MEM (Var x) i.inst_operands ==> lookup_var x a = lookup_var x u) ==>
       lift_result R (execution_equiv UNIV) (execution_equiv UNIV)
         (step_inst k ctx i a) (step_inst k ctx i u)` by
    (rpt strip_tac >> irule step_inst_preserves_R >> simp[]) >>
  `lift_result R (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx i s) (step_inst k ctx i u) /\
   lift_result R (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx i v) (step_inst k ctx i u)` by metis_tac[] >>
  qspecl_then [`k`,`ctx`,`i`,`t`,`s.vs_inst_idx`] mp_tac
    singleUseExpansionSupplySimTheory.sue_step_inst_idx_norm >>
  qpat_assum `Abbrev (v = _)` (fn th => ONCE_REWRITE_TAC[GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
  Cases_on `step_inst k ctx i s` >> Cases_on `step_inst k ctx i u` >>
  fs[lift_result_def] >>
  Cases_on `step_inst k ctx i v` >> fs[lift_result_def] >>
  Cases_on `step_inst k ctx i t` >>
  fs[lift_result_def,ao_cmp_exec_chunk_def,instIdxIndepTheory.exec_result_map_def,Abbr `R`] >>
  fs[venom_state_component_equality,ao_same_frame_def,state_equiv_def,execution_equiv_def,
     stateFrameTheory.execution_frame_updates,stateFrameTheory.execution_frame_def] >>
  rpt strip_tac >>
  rename1 `step_inst k ctx i u = OK mid` >>
  `~is_terminator i.inst_opcode` by metis_tac[venomExecProofsTheory.terminator_no_outputs,MEM] >>
  qspecl_then [`k`,`ctx`,`i`,`u`,`mid`] mp_tac venomExecPropsTheory.step_inst_fdom >>
  impl_tac >- simp[] >> strip_tac >>
  `lookup_var x mid <> NONE` by simp[lookup_var_def,finite_mapTheory.FLOOKUP_DEF] >>
  fs[lookup_var_def] >> metis_tac[]
QED

Theorem ao_place_inv_start:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  EVERY o2_label_positions_ok (fn_insts f0) /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply f0 /\
  fn_entry_label f0 = SOME s0.vs_current_bb /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE /\
  (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) ==>
  ao_place_inv ctx f0 s0 {} {} (ao_places f0) f0 supply
Proof
  strip_tac >>
  `fn_inst_ids_distinct f0 /\ ssa_form f0` by fs[wf_function_def,wf_ssa_def] >>
  simp[ao_place_inv_def,ao_fold_shape_def,LIST_REL_EL_EQN] >>
  conj_tac >- (conj_tac >- first_assum ACCEPT_TAC >> metis_tac[]) >>
  rpt strip_tac >>
  rename1 `n < LENGTH f0.fn_blocks` >>
  qabbrev_tac `bb = EL n f0.fn_blocks` >>
  `MEM bb f0.fn_blocks` by simp[Abbr `bb`,EL_MEM] >>
  qexists_tac `MAP (\i. [i]) bb.bb_instructions` >>
  `!xs:instruction list. FLAT (MAP (\i. [i]) xs) = xs` by (Induct >> simp[]) >>
  simp[EL_MAP,ao_waiting_def] >> rpt strip_tac >>
  rename1 `m < LENGTH bb.bb_instructions` >>
  qabbrev_tac `i = EL m bb.bb_instructions` >>
  `MEM i bb.bb_instructions` by simp[Abbr `i`,EL_MEM] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `(if i.inst_opcode = PHI then phi_edge_uses_wf f0 bb i else
      !v. MEM (Var v) i.inst_operands ==> def_available_at f0 bb (SOME i) v)` by
    metis_tac[wf_ssa_def,def_dominates_uses_def] >>
  simp[ao_place_def,ao_value_rel_def,ao_main_lookup_def] >>
  rpt gen_tac >> strip_tac >>
  `!x. MEM (Var x) i.inst_operands ==> lookup_var x s = lookup_var x t` by
    metis_tac[fn_ir_vars_member,operand_var_in_inst_uses] >>
  conj_tac
  >- (strip_tac >>
      `i.inst_opcode <> PHI` by metis_tac[venomExecProofsTheory.step_inst_phi_error] >>
      irule initial_place_step >> simp[] >>
      fs[] >> metis_tac[algebraicOptFreshnessProofsTheory.ao_ssa_producer_operand_not_output]) >>
  rpt strip_tac >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op t` by
    (Cases >> fs[ao_same_frame_def,state_equiv_def,execution_equiv_def,
                 stateFrameTheory.execution_frame_def,venom_state_component_equality,eval_operand_def]) >>
  `s.vs_prev_bb = t.vs_prev_bb` by fs[ao_same_frame_def,state_equiv_def] >>
  fs[eval_one_phi_def,AllCaseEqs()] >>
  metis_tac[venomExecProofsTheory.resolve_phi_MEM_el]
QED

(* A visit takes its two fresh pairs whether or not its rewrite uses them. *)
Theorem ao_place_inv_fresh:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  ao_alloc_fresh supply = (fr,supply') ==>
  ao_place_inv ctx f0 s0 truthy flipped rest g supply'
Proof
  strip_tac >>
  fs[ao_place_inv_def, ao_fold_shape_def] >>
  drule_all algebraicOptSupplyProofsTheory.ao_alloc_fresh_contract >>
  strip_tac >>
  gvs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
  rpt strip_tac >> res_tac >> simp[]
QED

Theorem ao_place_inv_outputs:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\ MEM i (fn_insts f0) ==>
  ?j. MEM j (fn_insts g) /\ j.inst_id = i.inst_id /\
      j.inst_outputs = i.inst_outputs
Proof
  strip_tac >>
  qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
  qpat_x_assum `MEM i (fn_insts f0)` (strip_assume_tac o REWRITE_RULE
    [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _`
    (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
  qexists_tac `j` >> simp[unitLabelMapIdentityTheory.fn_insts_MEM] >>
  qexists_tac `y` >> simp[MEM_FLAT] >> metis_tac[]
QED

(* Two texts for the chunks of ao_put_place_inv.  An instruction of g with an id
   of f0 stands in the chunk of f0's instruction with that id and in no other. *)
Theorem ao_place_inv_owner:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM (b0,b) (ZIP (f0.fn_blocks,g.fn_blocks)) /\
  b.bb_instructions = FLAT cs /\
  LIST_REL (\i c. ?j. MEM j c /\ j.inst_id = i.inst_id)
    b0.bb_instructions cs /\
  MEM (i,c) (ZIP (b0.bb_instructions,cs)) /\ MEM j c /\
  MEM j.inst_id (MAP (\i. i.inst_id) (fn_insts f0)) ==>
  j.inst_id = i.inst_id
Proof
  strip_tac >> fs[MEM_MAP, unitLabelMapIdentityTheory.fn_insts_MEM] >> rename1 `MEM source other.bb_instructions` >>
  qpat_x_assum `LIST_REL _ b0.bb_instructions cs` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM (i,c) _` (qx_choose_then `m` strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_ZIP, ASSUME ``LENGTH b0.bb_instructions = LENGTH (cs:instruction list list)``]) >>
  qpat_x_assum `ao_place_inv _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
  qpat_x_assum `MEM _ f0.fn_blocks` (qx_choose_then `a` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `LIST_REL _ f0.fn_blocks g.fn_blocks` (strip_assume_tac o REWRITE_RULE [LIST_REL_EL_EQN]) >>
  qpat_x_assum `MEM (b0,b) _` (qx_choose_then `d` strip_assume_tac o SIMP_RULE (srw_ss()) [MEM_ZIP, ASSUME ``LENGTH f0.fn_blocks = LENGTH g.fn_blocks``]) >>
  qpat_x_assum `!n. n < LENGTH f0.fn_blocks ==> _` (qspec_then `a` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >>
  qpat_x_assum `MEM source other.bb_instructions` (qx_choose_then `h0` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `!n. n < LENGTH (EL a f0.fn_blocks).bb_instructions ==> _` (qspec_then `h0` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _` (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
  `d = a` by
    (qspecl_then [`g.fn_blocks`, `\bb. MAP (\u. u.inst_id) bb.bb_instructions`, `d`, `a`, `j.inst_id`]
      mp_tac all_distinct_flat_map_el_disjoint >>
     fs[fn_inst_ids_distinct_def, MEM_FLAT, MEM_MAP] >> metis_tac[EL_MEM]) >>
  qpat_x_assum `d = a` SUBST_ALL_TAC >>
  qpat_x_assum `!n. n < LENGTH b0.bb_instructions ==> _` (qspec_then `h0` mp_tac) >> impl_tac >- metis_tac[] >> strip_tac >>
  `ALL_DISTINCT (FLAT (MAP (MAP (\u. u.inst_id)) cs))` by
    (simp[GSYM MAP_FLAT] >> metis_tac[fn_inst_ids_block_distinct, EL_MEM]) >>
  `h0 = m` by
    (qspecl_then [`cs`, `MAP (\u. u.inst_id)`, `m`, `h0`, `j.inst_id`]
      mp_tac all_distinct_flat_map_el_disjoint >> fs[MEM_MAP] >> metis_tac[]) >>
  gvs[]
QED

(* The visited place: the block and instruction i of f0 there, against the
   instruction j of g the visit finds.  Only an ISZERO of f0 may stand in g as
   an ASSIGN.  An i that is neither ISZERO nor ASSERT stands there as it is,
   alone in its chunk. *)
Theorem ao_place_inv_slot:
  ao_place_inv ctx f0 s0 truthy flipped ((lbl,idx,id)::rest) g supply /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME j ==>
  ?bb i.
    MEM bb f0.fn_blocks /\ bb.bb_label = lbl /\
    get_instruction bb idx = SOME i /\ i.inst_id = id /\
    (j.inst_opcode <> ASSIGN ==> j.inst_opcode = i.inst_opcode) /\
    (i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT ==>
       j = i /\
       !chunk. ao_waiting f0 (truthy UNION flipped) i chunk ==> chunk = [i])
Proof
  strip_tac >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM (lbl,idx,id) (ao_places f0)` by metis_tac[MEM_APPEND, MEM] >>
  drule ao_places_member >> strip_tac >>
  `MEM i bb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM i.inst_id (MAP (SND o SND) ((lbl,idx,id)::rest))` by simp[] >>
  `?chunk. ao_waiting f0 (truthy UNION flipped) i chunk /\ MEM j chunk /\
           (!u. MEM u chunk ==> MEM u (fn_insts g))` by
    (drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     rename1 `ao_place _ _ _ _ _ _ parts` >>
     qpat_assum `ao_place _ _ _ _ _ _ _`
       (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
     `!u. MEM u parts ==> MEM u (fn_insts g)` by metis_tac[MEM_FLAT, MEM_fn_insts] >>
     `j' = j` by metis_tac[fn_insts_id_unique] >> metis_tac[]) >>
  qexistsl_tac [`bb`, `i`] >> asm_simp_tac bool_ss [] >>
  `!u. MEM u chunk /\ u.inst_id = id ==> u = j` by
    metis_tac[fn_insts_id_unique] >>
  conj_tac
  >- (qpat_x_assum `ao_waiting _ _ _ chunk`
        (strip_assume_tac o REWRITE_RULE [ao_waiting_def])
      >- (qpat_x_assum `MEM j chunk` mp_tac >> asm_simp_tac (srw_ss()) [])
      >- (qpat_x_assum `MEM j chunk` mp_tac >> asm_simp_tac (srw_ss()) [] >> strip_tac >> gvs[]) >>
      rename1 `chunk = [iz; i with inst_operands := [Var tmp]]` >>
      `(i with inst_operands := [Var tmp]) = j` by
        (first_x_assum irule >> simp[]) >>
      pop_assum (SUBST1_TAC o SYM) >> simp[]) >>
  strip_tac >>
  `chunk = [i]` by
    (qpat_x_assum `ao_waiting _ _ _ chunk` mp_tac >> simp[ao_waiting_def]) >>
  conj_tac >- metis_tac[MEM] >>
  simp[ao_waiting_def]
QED

(* An instruction of g that is neither truthy nor an ASSIGN reads, once
   resolved, no variable whose value the fold has changed; nor does what the
   pass makes of it, at f0's variables.  dfg0 and dfg are any. *)
Theorem ao_place_inv_exact_reads:
  wf_ssa f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM i (fn_insts g) /\
  ~is_truthy_inst i.inst_opcode /\ i.inst_opcode <> ASSIGN /\
  ao_alloc_fresh supply = (fr,supply') /\
  live = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) /\
  out = ao_transform_inst dfg ra lbl idx live fr i ==>
  (!x. MEM (Var x) (ao_resolve_iszero_inst live i).inst_operands ==>
     x NOTIN truthy UNION flipped) /\
  (!u x. MEM u out /\ MEM (Var x) u.inst_operands /\
         MEM x (fn_ir_vars f0) ==>
     x NOTIN truthy UNION flipped)
Proof
  strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `!v chn. ALOOKUP live v = SOME chn ==>
     ALOOKUP (ao_compute_iszero_targets (fn_insts f0)) v = SOME chn` by
    (rpt strip_tac >> simp_tac bool_ss [GSYM ao_compute_fn_iszero_targets_def] >>
     irule alookup_filter_distinct >> conj_tac
     >- fs[wf_ssa_def, ao_compute_fn_iszero_targets_distinct] >>
     qpat_x_assum `ALOOKUP live _ = SOME _` mp_tac >>
     asm_simp_tac bool_ss [ao_live_targets_def] >> strip_tac >>
     goal_assum (drule_at Any)) >>
  qpat_x_assum `live = _` kall_tac >>
  `!x. MEM (Var x) (ao_resolve_iszero_inst live i).inst_operands ==>
       x NOTIN truthy UNION flipped` by
    (simp_tac (srw_ss()) [ao_resolve_iszero_inst_def, MEM_MAP, PULL_EXISTS] >>
     rpt gen_tac >> Cases_on `y` >> simp[ao_resolve_iszero_op_def] >>
     rpt gen_tac >> strip_tac >>
     rename1 `MEM (Var v) i.inst_operands` >>
     `v NOTIN truthy UNION flipped` by metis_tac[] >>
     qpat_x_assum `Var x = _` mp_tac >>
     Cases_on `ALOOKUP live v` >> fs[IN_UNION] >>
     rename1 `ALOOKUP live v = SOME chn` >>
     `i.inst_opcode <> JNZ /\ i.inst_opcode <> ASSERT /\
       i.inst_opcode <> ASSERT_UNREACHABLE /\ i.inst_opcode <> ISZERO` by
       fs[is_truthy_inst_def] >>
     qabbrev_tac `m = 2 - (LENGTH chn - 1) MOD 2` >>
     asm_simp_tac (srw_ss()) [LET_THM, GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (m = 2 - (LENGTH chn - 1) MOD 2)``))] >>
     reverse IF_CASES_TAC >- fs[] >> strip_tac >>
     `SUC (PRE m) = m` by
       (`(LENGTH chn - 1) MOD 2 < 2` by simp[] >>
        unabbrev_all_tac >> decide_tac) >>
     `ALOOKUP (ao_compute_iszero_targets (fn_insts f0)) v = SOME chn` by metis_tac[] >>
     drule ao_compute_iszero_targets_adjacent >>
     disch_then (qspec_then `PRE m` mp_tac) >> simp[] >> strip_tac >>
     qpat_assum `!i. MEM i (fn_insts f0) /\ _ ==> _` drule_all >>
     strip_tac >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[MEM]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  `fr "xor" = fr "not" /\ ~MEM (SND (fr "not")) (fn_ir_vars f0) /\
                         ~MEM (SND (fr "iz")) (fn_ir_vars f0)` by
    (qpat_assum `ao_alloc_fresh _ = _`
       (strip_assume_tac o MATCH_MP algebraicOptSupplyProofsTheory.ao_alloc_fresh_props) >>
     qpat_assum `ir_supply_covers_fn supply f0`
       (strip_assume_tac o BETA_RULE o REWRITE_RULE [ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]) >>
     asm_simp_tac bool_ss [] >> rpt strip_tac >>
     qpat_x_assum `!x. MEM x (fn_ir_vars f0) ==> MEM x _` drule >> simp[]) >>
  `ao_rewrite_layout i fr out` by metis_tac[ao_transform_inst_layout] >>
  rpt strip_tac >> qpat_x_assum `MEM u out` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  qpat_x_assum `u = EL _ out` SUBST_ALL_TAC >>
  qpat_x_assum `out = _` (fn eq => drule_all (REWRITE_RULE [GSYM eq]
    (Q.INST [`inst` |-> `i`, `targets` |-> `live`]
       algebraicOptChunkDominanceTheory.ao_transform_inst_chunk_use))) >>
  strip_tac >- metis_tac[] >>
  qpat_x_assum `ao_rewrite_layout _ _ _` mp_tac >>
  simp[ao_rewrite_layout_def, MAP_EQ_CONS, MAP_EQ_NIL, PULL_EXISTS] >>
  rpt strip_tac >> gvs[] >>
  rpt (qpat_x_assum `[SND (fr _)] = _.inst_outputs` (assume_tac o SYM)) >>
  `h = 0 \/ h = 1` by decide_tac >> gvs[]
QED

(* A truthy instruction sees a variable only through zero or non-zero:
   step_inst_result_equiv with that in place of its unread variables. *)
Theorem ao_truthy_step_equiv:
  inst_wf inst /\ is_truthy_inst inst.inst_opcode /\ state_equiv vars s t /\
  (!x. MEM (Var x) inst.inst_operands ==>
     ao_main_lookup F (lookup_var x s) (lookup_var x t)) ==>
  lift_result (state_equiv vars) (execution_equiv vars) (execution_equiv vars)
    (step_inst k ctx inst s) (step_inst k ctx inst t)
Proof
  strip_tac >>
  `!op. MEM op inst.inst_operands ==>
    ao_main_lookup F (eval_operand op s) (eval_operand op t)` by
    (Cases >> simp[eval_operand_def] >> strip_tac >>
     rename1 `MEM (Label l) _` >>
     `eval_operand (Label l) s = eval_operand (Label l) t` by
       (irule stateEquivProofsTheory.eval_operand_equiv >> qexists_tac `vars` >> simp[]) >>
     Cases_on `FLOOKUP t.vs_labels l` >> fs[ao_main_lookup_def, eval_operand_def]) >>
  `state_equiv vars (set_returndata [] s) (set_returndata [] t)` by
    (qpat_assum `state_equiv vars s t` (strip_assume_tac o REWRITE_RULE [state_equiv_frame]) >>
     rewrite_tac[state_equiv_frame] >> conj_tac >- fs[set_returndata_def, lookup_var_def] >>
     fs[set_returndata_def, stateFrameTheory.state_frame_def]) >>
  qpat_x_assum `is_truthy_inst _` (strip_assume_tac o REWRITE_RULE [is_truthy_inst_def]) >>
  fs[inst_wf_def, LENGTH_EQ_1] >>
  qpat_x_assum `!op. MEM op _ ==> _` (qspec_then `HD inst.inst_operands` mp_tac) >>
  simp[ao_main_lookup_def] >> strip_tac >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure1_def] >>
  rpt (IF_CASES_TAC >> fs[]) >>
  fs[lift_result_def, stateEquivProofsTheory.update_var_preserves,
     stateEquivProofsTheory.jump_to_preserves] >>
  metis_tac[stateEquivProofsTheory.halt_state_preserves,
    stateEquivProofsTheory.revert_state_preserves, state_equiv_def]
QED

(* A place under another relation: R' follows from R on what i writes, and gives
   R back on what the chunk reads. *)
Theorem ao_place_other_rel:
  ao_place ctx f0 s0 R bb i chunk /\
  (!x a b. MEM x i.inst_outputs /\ R x a b ==> R' x a b) /\
  (!u x a b.
     MEM u chunk /\ MEM (Var x) u.inst_operands /\ MEM x (fn_ir_vars f0) /\
     R' x a b ==>
     R x a b) ==>
  ao_place ctx f0 s0 R' bb i chunk
Proof
  strip_tac >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_def]) >>
  rewrite_tac[ao_place_def] >> asm_simp_tac bool_ss [] >>
  conj_tac >- (qexists_tac `j` >> simp[]) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `!n k s t. _ ==> _ /\ _` (qspecl_then [`n`,`k`,`s`,`t`] mp_tac) >>
  impl_tac >- (asm_simp_tac bool_ss [] >> metis_tac[]) >>
  strip_tac >> conj_tac
  >- (strip_tac >> irule passSimulationPropsTheory.lift_result_weaken >>
      qexistsl_tac [`\a b. ao_same_frame a b /\
          !x. MEM x i.inst_outputs ==> R x (lookup_var x a) (lookup_var x b)`,
        `execution_equiv UNIV`] >> simp[] >> metis_tac[]) >>
  rpt strip_tac >>
  `MEM out i.inst_outputs` by metis_tac[ao_eval_one_phi_output] >>
  metis_tac[]
QED

(* One chunk from two states that agree but on vars and on their index in the
   block, where the chunk reads nothing of vars. *)
Theorem ao_chunk_replay:
  !chunk k ctx vars s t.
    state_equiv vars s (t with vs_inst_idx := s.vs_inst_idx) /\
    (!j x. MEM j chunk /\ MEM (Var x) j.inst_operands ==> x NOTIN vars) ==>
    lift_result
      (\s' t'. state_equiv vars s' (t' with vs_inst_idx := s'.vs_inst_idx))
      (execution_equiv vars) (execution_equiv vars)
      (ao_cmp_exec_chunk k ctx chunk s) (ao_cmp_exec_chunk k ctx chunk t)
Proof
  Induct >- simp[ao_cmp_exec_chunk_def, lift_result_def] >>
  rpt gen_tac >> strip_tac >> fs[MEM] >>
  `result_equiv vars (step_inst k ctx h s)
      (step_inst k ctx h (t with vs_inst_idx := s.vs_inst_idx))` by
    (irule execEquivProofsTheory.step_inst_result_equiv_full >> simp[] >> metis_tac[]) >>
  `result_idx_zero (step_inst k ctx h (t with vs_inst_idx := s.vs_inst_idx)) =
     result_idx_zero (step_inst k ctx h t)` by simp[step_inst_idx_zero] >>
  Cases_on `step_inst k ctx h s` >>
  Cases_on `step_inst k ctx h (t with vs_inst_idx := s.vs_inst_idx)` >>
  gvs[result_equiv_def] >>
  Cases_on `step_inst k ctx h t` >>
  gvs[result_idx_zero_def, instIdxIndepTheory.exec_result_map_def,
      result_equiv_def, ao_cmp_exec_chunk_def, lift_result_def]
  >- (first_x_assum irule >> conj_tac >- metis_tac[] >>
      qpat_assum `_ with vs_inst_idx := 0 = _ with vs_inst_idx := 0`
        (assume_tac o AP_TERM ``\u:venom_state. u with vs_inst_idx := SUC s.vs_inst_idx``) >>
      fs[] >> metis_tac[execEquivProofsTheory.state_equiv_inst_idx]) >>
  qpat_assum `_ with vs_inst_idx := 0 = _ with vs_inst_idx := 0`
    (fn th => map_every assume_tac [AP_TERM ``\u:venom_state. u.vs_vars`` th,
                                   AP_TERM ``execution_frame`` th]) >>
  fs[execution_equiv_def, lookup_var_def] >> metis_tac[]
QED

(* A chunk the put did not touch, once more variables are truthy: only truthy
   instructions of it read them, and i writes none of them.  Its run from t is
   its run from t with those variables set to their values in s, for a truthy
   instruction does the same at both. *)
Theorem ao_place_more_truthy:
  ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i chunk /\
  truthy SUBSET truthy' /\
  (!x. x IN truthy' /\ x NOTIN truthy ==>
     ~MEM x i.inst_outputs /\
     !u. MEM u chunk /\ MEM (Var x) u.inst_operands ==>
         is_truthy_inst u.inst_opcode) ==>
  ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb i chunk
Proof
  strip_tac >>
  qabbrev_tac `D = {x | x IN truthy' /\ x NOTIN truthy /\ x NOTIN flipped /\
    MEM x (fn_ir_vars f0) /\ ?u. MEM u chunk /\ MEM (Var x) u.inst_operands}` >>
  `!cs k a b. EVERY (\u. inst_wf u /\
        (!x. x IN D ==> ~MEM x u.inst_outputs /\
          (MEM (Var x) u.inst_operands ==> is_truthy_inst u.inst_opcode))) cs /\
      (1 < LENGTH cs ==> EVERY (\u. ~is_terminator u.inst_opcode) cs) /\
      state_equiv D a b /\
      (!x. x IN D ==> ao_main_lookup F (lookup_var x a) (lookup_var x b)) ==>
      result_equiv D (ao_cmp_exec_chunk k ctx cs a) (ao_cmp_exec_chunk k ctx cs b)` by
    (Induct >> simp[ao_cmp_exec_chunk_def, result_equiv_def] >> rpt gen_tac >> strip_tac >>
     `result_equiv D (step_inst k ctx h a) (step_inst k ctx h b)` by
       (Cases_on `is_truthy_inst h.inst_opcode`
        >- (rewrite_tac[stateEquivPropsTheory.result_equiv_is_lift_result] >>
            irule ao_truthy_step_equiv >> simp[] >> rpt strip_tac >>
            Cases_on `x IN D` >> fs[ao_main_lookup_def, state_equiv_def, execution_equiv_def] >>
            Cases_on `lookup_var x b` >> metis_tac[]) >>
        irule execEquivProofsTheory.step_inst_result_equiv_full >> simp[] >> metis_tac[]) >>
     Cases_on `step_inst k ctx h a` >> Cases_on `step_inst k ctx h b` >>
     gvs[result_equiv_def] >>
     rename1 `step_inst k ctx h a = OK c` >>
     rename1 `step_inst k ctx h b = OK d` >>
     `state_equiv D (c with vs_inst_idx := SUC a.vs_inst_idx)
                      (d with vs_inst_idx := SUC b.vs_inst_idx)` by
       fs[state_equiv_def, execution_equiv_def, lookup_var_def] >>
     Cases_on `cs` >- simp[ao_cmp_exec_chunk_def, result_equiv_def] >>
     first_x_assum irule >> simp[] >>
     `~is_terminator h.inst_opcode` by fs[] >>
     simp[lookup_var_def] >> rpt strip_tac >>
     metis_tac[venomInstPropsTheory.step_preserves_non_output_vars, lookup_var_def]) >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_def]) >>
  rewrite_tac[ao_place_def] >> asm_simp_tac bool_ss [] >>
  conj_tac >- (qexists_tac `j` >> simp[]) >>
  ntac 3 (conj_tac >- first_assum ACCEPT_TAC) >>
  map_every qx_gen_tac [`n`, `k`, `s`, `t`] >> strip_tac >>
  qabbrev_tac `r = t with vs_vars :=
    FUNION (DRESTRICT s.vs_vars D) (DRESTRICT t.vs_vars (COMPL D))` >>
  `!x. lookup_var x r = if x IN D then lookup_var x s else lookup_var x t` by
    (rw[Abbr `r`, lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT, finite_mapTheory.FLOOKUP_FUNION] >>
     CASE_TAC >> simp[]) >>
  `ao_same_frame s r /\ state_equiv D r t` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, Abbr `r`] >>
  `!j x. MEM j chunk /\ MEM (Var x) j.inst_operands /\ MEM x (fn_ir_vars f0) ==>
    ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x r)` by
    (map_every qx_gen_tac [`u`, `x`] >> strip_tac >> Cases_on `x IN D`
     >- (`x NOTIN flipped /\ x NOTIN truthy` by fs[Abbr `D`] >>
         Cases_on `lookup_var x s` >> simp[ao_value_rel_def, ao_main_lookup_def]) >>
     `x NOTIN flipped ==> (x IN truthy <=> x IN truthy')` by
       (qpat_x_assum `x NOTIN D` mp_tac >> simp[Abbr `D`] >> metis_tac[SUBSET_DEF]) >>
     qpat_x_assum `!j x. _ ==> ao_value_rel truthy' flipped _ _ _`
       (qspecl_then [`u`, `x`] mp_tac) >>
     Cases_on `x IN flipped` >> fs[ao_value_rel_def]) >>
  qpat_x_assum `!n k s t. _ ==> _ /\ _` (qspecl_then [`n`, `k`, `s`, `r`] mp_tac) >>
  impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> strip_tac >>
  `!x. x IN D ==> x NOTIN flipped /\ ~MEM x i.inst_outputs /\
     ao_main_lookup F (lookup_var x r) (lookup_var x t)` by
    (rw[Abbr `D`] >> rename1 `MEM u chunk` >>
     qpat_assum `!j x. _ ==> ao_value_rel truthy' flipped _ _ _`
       (qspecl_then [`u`, `x`] mp_tac) >> fs[ao_value_rel_def]) >>
  `!x a b. ao_value_rel truthy flipped x a b ==> ao_value_rel truthy' flipped x a b` by
    (rpt strip_tac >> Cases_on `x IN flipped` >> Cases_on `x IN truthy` >> Cases_on `x IN truthy'` >>
     gvs[SUBSET_DEF, ao_value_rel_def, ao_main_lookup_def] >> Cases_on `a` >> fs[]) >>
  conj_tac
  >- (strip_tac >>
      `result_equiv D (ao_cmp_exec_chunk k ctx chunk r) (ao_cmp_exec_chunk k ctx chunk t)` by
        (first_x_assum irule >> fs[EVERY_MEM] >> rpt strip_tac >>
         fs[Abbr `D`] >> metis_tac[]) >>
      Cases_on `ao_cmp_exec_chunk k ctx chunk r` >> Cases_on `ao_cmp_exec_chunk k ctx chunk t` >>
      fs[result_equiv_def] >> Cases_on `step_inst k ctx i s` >> fs[lift_result_def] >>
      qpat_x_assum `!cs k a b. _` kall_tac >>
      FULL_SIMP_TAC bool_ss [ao_same_frame_def, state_equiv_def, execution_equiv_def,
        IN_UNIV, stateFrameTheory.execution_frame_updates, venom_state_accfupds] >> metis_tac[]) >>
  qpat_x_assum `!cs k a b. _` kall_tac >> rpt strip_tac >>
  `MEM (HD chunk) chunk` by (Cases_on `chunk` >> fs[]) >>
  `eval_one_phi r (HD chunk) = eval_one_phi t (HD chunk)` by
    (match_mp_tac (Q.SPECL [`D`, `{}`, `r`, `t`, `HD chunk`] ao_cmp_eval_one_phi) >>
     FULL_SIMP_TAC bool_ss [algebraicOptCmpSimulationProofsTheory.ao_cmp_state_rel_def,
       state_equiv_def, execution_equiv_def, NOT_IN_EMPTY] >>
     fs[EVERY_MEM, Abbr `D`, is_truthy_inst_def] >> metis_tac[]) >>
  metis_tac[]
QED

(* What a visit's put owes besides its places, at any opcode: the names it
   writes, the ids, the SSA form and the supply.  dfg0 and dfg are any. *)
Theorem ao_place_inv_put_supply:
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  ao_alloc_fresh supply = (fr,supply') /\
  targets = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) /\
  out = ao_transform_inst dfg ra lbl idx targets fr i /\
  g' = ao_put id out g ==>
  (!u x. MEM u out /\ MEM x u.inst_outputs ==>
     MEM x i.inst_outputs \/ ~MEM x supply.irs_used_vars) /\
  fn_inst_ids_distinct g' /\ ssa_form g' /\
  set supply.irs_used_vars SUBSET set supply'.irs_used_vars /\
  ir_supply_inst_ok supply' /\ ir_supply_covers_fn supply' f0 /\
  ir_supply_covers_fn supply' g'
Proof
  strip_tac >> drule_all ao_place_inv_fresh >> strip_tac >>
  `fn_inst_ids_distinct g /\ ssa_form g /\ ir_supply_inst_ok supply /\
    ir_supply_covers_fn supply g /\ ir_supply_covers_fn supply f0 /\
    EVERY o2_label_positions_ok (fn_insts f0) /\
    ir_supply_inst_ok supply' /\ ir_supply_covers_fn supply' f0 /\
    ir_supply_covers_fn supply' g` by fs[ao_place_inv_def, ao_fold_shape_def] >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_bounds >> strip_tac >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >> strip_tac >>
  `ao_rewrite_layout i fr out` by simp[ao_transform_inst_layout] >>
  `fn_inst_ids_distinct g' /\ ssa_form g'` by
    metis_tac[ao_put_ids_distinct, ao_put_distinct,
              algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound] >>
  qpat_assum `out = _` (fn def =>
    mp_tac (Q.SPECL [`supply`, `fr`, `supply'`, `i`]
      algebraicOptMainShapeProofsTheory.ao_transform_inst_supply_keys
      |> REWRITE_RULE [GSYM def])) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  `!u x. MEM u out /\ MEM x u.inst_outputs ==>
      MEM x i.inst_outputs \/ ~MEM x supply.irs_used_vars` by
    (qpat_assum `set (FLAT _) SUBSET _`
       (mp_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS]) >>
     metis_tac[]) >>
  simp[] >>
  `!v chain. ALOOKUP targets v = SOME chain ==>
      MEM (v,chain) (ao_compute_iszero_targets (fn_insts f0))` by
    (rpt strip_tac >> drule alistTheory.ALOOKUP_MEM >>
     fs[ao_live_targets_def, ao_compute_fn_iszero_targets_def, MEM_FILTER]) >>
  (conj_tac >- metis_tac[]) >>
  qabbrev_tac `P = \op. set (operand_vars [op]) SUBSET set supply.irs_used_vars /\
    ~is_label_operand op` >>
  `EVERY (\j. j.inst_opcode = ISZERO ==> EVERY P j.inst_operands /\
    EVERY (P o Var) j.inst_outputs) (fn_insts f0)` by
    (simp[EVERY_MEM] >> gen_tac >> ntac 2 strip_tac >>
     `set (inst_ir_vars j) SUBSET set supply.irs_used_vars` by
       metis_tac[ao_cmp_covered_inst_vars] >>
     `o2_label_positions_ok j` by fs[EVERY_MEM] >>
     qpat_x_assum `o2_label_positions_ok j` mp_tac >>
     asm_simp_tac (srw_ss()) [o2_label_positions_ok_def, unitShapeDefsTheory.label_positions_ok_def,
                             EVERY_MEM] >> strip_tac >>
     qpat_x_assum `set (inst_ir_vars j) SUBSET _` mp_tac >>
     simp[inst_ir_vars_def, LIST_TO_SET_APPEND, UNION_SUBSET, inst_uses_def] >>
     pure_once_rewrite_tac[ao_operand_support] >>
     simp[Abbr `P`, EVERY_MEM, combinTheory.o_DEF, operand_vars_def, operand_var_def,
          stackPlanTypesTheory.is_label_operand_def, SUBSET_DEF] >> metis_tac[]) >>
  drule algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_member_property >>
  simp[EVERY_MEM, Abbr `P`] >> strip_tac >>
  `MEM i.inst_id supply'.irs_used_inst_ids /\
    set (inst_ir_labels i) SUBSET set supply'.irs_used_labels` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, SUBSET_DEF,
        fn_ir_inst_ids_def, block_ir_inst_ids_def, fn_ir_labels_def, blocks_ir_labels_mem,
        unitLabelMapIdentityTheory.fn_insts_MEM, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     metis_tac[unitShapeDefsTheory.MEM_fn_insts_blocks_iff]) >>
  qpat_assum `out = _` (fn th => REWRITE_TAC [GSYM th]) >> irule ao_put_covers >>
  simp_tac bool_ss [ASSUME ``ir_supply_covers_fn supply' g``] >>
  `set (inst_ir_vars i) SUBSET set supply.irs_used_vars` by metis_tac[ao_cmp_covered_inst_vars] >>
  `!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==>
     set (operand_vars [op]) SUBSET set supply.irs_used_vars` by metis_tac[] >>
  drule_all algebraicOptMainShapeProofsTheory.ao_transform_inst_supply_vars >> strip_tac >>
  `!v chain op. ALOOKUP targets v = SOME chain /\ MEM op chain ==> ~is_label_operand op`
    by metis_tac[] >>
  drule (Q.INST [`inst` |-> `i`, `dfg` |-> `dfg`, `ra` |-> `ra`, `lbl` |-> `lbl`,
                 `idx` |-> `idx`, `fr` |-> `fr`] ao_transform_inst_labels) >> strip_tac >>
  qpat_x_assum `targets = _` SUBST_ALL_TAC >>
  simp_tac bool_ss [EVERY_MEM] >> qx_gen_tac `j` >> strip_tac >>
  `MEM j.inst_id supply'.irs_used_inst_ids` by
    (qpat_x_assum `set (MAP (\i. i.inst_id) _) SUBSET _`
      (qspec_then `j` mp_tac o SIMP_RULE (srw_ss()) [SUBSET_DEF, MEM_MAP, PULL_EXISTS]) >>
     qpat_x_assum `MEM i.inst_id supply'.irs_used_inst_ids` mp_tac >> simp[] >> metis_tac[]) >>
  conj_tac >- first_assum ACCEPT_TAC >>
  conj_tac >- (qpat_x_assum `ir_supply_inst_ok supply'` (mp_tac o REWRITE_RULE [ir_supply_inst_ok_def, EVERY_MEM]) >>
               metis_tac[]) >>
  conj_tac >- (qpat_assum `!ra lbl idx dfg. EVERY _ _` (qspecl_then [`ra`, `lbl`, `idx`, `dfg`] mp_tac) >>
               simp_tac bool_ss [EVERY_MEM] >> metis_tac[]) >>
  metis_tac[SUBSET_TRANS]
QED

(* What a visit's put owes of its reads, at any opcode: an ISZERO of f0 is left
   as g has it, and a variable whose value the fold has changed is read by
   truthy instructions and ASSIGNs only, by an ISZERO only if not flipped.
   dfg0 and dfg are any. *)
Theorem ao_place_inv_put_reads:
  wf_ssa f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME j /\
  MEM i (fn_insts f0) /\ i.inst_id = j.inst_id /\
  ao_alloc_fresh supply = (fr,supply') /\
  targets = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) /\
  out = ao_transform_inst dfg ra lbl idx targets fr j ==>
  (i.inst_opcode = ISZERO ==> out = [j]) /\
  (!u x. MEM u out /\ MEM (Var x) u.inst_operands ==>
     (x IN truthy UNION flipped ==>
        is_truthy_inst u.inst_opcode \/ u.inst_opcode = ASSIGN) /\
     (u.inst_opcode = ISZERO ==> x NOTIN flipped))
Proof
  strip_tac >>
  `EVERY (\u. u.inst_opcode = ISZERO) (DROP 1 out)` by
    (qpat_x_assum `out = _` SUBST1_TAC >> qpat_x_assum `targets = _` kall_tac >>
     simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
     rpt (IF_CASES_TAC >> simp[]) >>
     Cases_on `ao_opt_producer dfg (ao_resolve_iszero_inst targets j)` >> simp[]
     >~ [`ao_opt_producer _ _ = SOME _`]
     >- (drule ao_opt_producer_shape >> strip_tac >> simp[ao_post_flip_result_def]) >>
     qabbrev_tac `inst = ao_pre_flip_inst (ao_resolve_iszero_inst targets j)` >>
     simp_tac bool_ss [ao_peephole_inst_def, LET_THM] >>
     Cases_on `inst.inst_operands` >> simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def,
       ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def,
       ao_opt_comparator_def, ao_post_flip_result_def] >>
     Cases_on `t` >> simp[ao_post_flip_result_def] >>
     Cases_on `t'` >> simp[ao_post_flip_result_def] >>
     rpt ((IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC ORELSE pairarg_tac) >>
          simp[ao_post_flip_result_def, ao_cmp_prefer_iz_zero_def,
       ao_cmp_prefer_iz_max_def, ao_cmp_prefer_iz_general_def, ao_post_flip_inst_shape])) >>
  drule FIND_MEM >> strip_tac >> drule FIND_P >> strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >> strip_tac >>
  `!x. x IN flipped ==> MEM x supply.irs_used_vars` by
    (rpt strip_tac >> qpat_assum `!x. x IN flipped ==> _` drule >> strip_tac >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_member,
        unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  `!m n x. m < n /\ n < LENGTH out /\ MEM x (EL m out).inst_outputs ==> x NOTIN flipped` by
    (rpt gen_tac >> strip_tac >>
     `ao_rewrite_layout j fr out` by simp[ao_transform_inst_layout] >>
     qpat_x_assum `out = _` kall_tac >> qpat_x_assum `targets = _` kall_tac >>
     qpat_x_assum `ao_rewrite_layout _ _ _` (strip_assume_tac o REWRITE_RULE [ao_rewrite_layout_def]) >>
     qpat_x_assum `MAP _ out = _` (fn eq =>
       assume_tac (SIMP_RULE (srw_ss()) [] (AP_TERM ``LENGTH:(num # string list) list -> num`` eq)) >>
       mp_tac (AP_TERM ``EL m:(num # string list) list -> num # string list`` eq)) >>
     `m < LENGTH out /\ m + 1 < LENGTH out /\ (m = 0 \/ m = 1)` by decide_tac >>
     fs[EL_MAP] >> strip_tac >> fs[] >> metis_tac[]) >>
  `!x chn. ALOOKUP targets x = SOME chn ==> x NOTIN truthy UNION flipped` by
    (rpt strip_tac >>
     `ALOOKUP (ao_compute_iszero_targets (fn_insts f0)) x = SOME chn` by
       (PURE_REWRITE_TAC [GSYM ao_compute_fn_iszero_targets_def] >>
        irule alookup_filter_distinct >>
        fs[ao_live_targets_def, wf_ssa_def, ao_compute_fn_iszero_targets_distinct] >> metis_tac[]) >>
     drule ao_compute_iszero_targets_min_length >> strip_tac >>
     drule ao_compute_iszero_targets_witnesses >> strip_tac >>
     qpat_x_assum `ao_chain_edges _ _` (mp_tac o REWRITE_RULE [ao_chain_edges_def]) >>
     disch_then (qspec_then `LENGTH chn - 2` mp_tac) >>
     `SUC (LENGTH chn - 2) = LENGTH chn - 1 /\ LENGTH chn - 1 < LENGTH chn` by decide_tac >>
     fs[GSYM arithmeticTheory.PRE_SUB1, GSYM LAST_EL] >> rpt strip_tac >>
     qpat_assum `!i. MEM i (fn_insts f0) /\ i.inst_opcode = ISZERO ==> _`
       drule_all >> strip_tac >> gvs[DISJOINT_ALT]) >>
  `?chunk. ao_waiting f0 (truthy UNION flipped) i chunk /\ MEM j chunk /\ inst_wf j` by
    (qpat_assum `MEM i (fn_insts f0)`
       (strip_assume_tac o REWRITE_RULE [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
     drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     rename1 `ao_place _ _ _ _ bb i chunk` >>
     qpat_assum `ao_place _ _ _ _ bb i chunk` (strip_assume_tac o REWRITE_RULE [ao_place_def]) >>
     `MEM j' (fn_insts g)` by metis_tac[MEM_FLAT, MEM_fn_insts] >>
     `j' = j` by metis_tac[fn_insts_id_unique] >>
     qexists_tac `chunk` >> gvs[MEM_MAP, EVERY_MEM] >> metis_tac[]) >>
  `j.inst_opcode = ISZERO ==> out = [j]` by
    (strip_tac >> drule ao_inst_wf_unary >> simp[LENGTH_EQ_NUM_compute] >>
     strip_tac >> gvs[algebraicOptIszeroPreservationProofsTheory.ao_transform_iszero]) >>
  conj_tac
  >- (strip_tac >> qpat_x_assum `ao_waiting _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_waiting_def]) >>
      gvs[] >>
      Cases_on `ALOOKUP (ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0)) v` >>
      simp[ao_transform_inst_def, ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def,
           instruction_component_equality] >> metis_tac[]) >>
  Cases_on `j.inst_opcode = ISZERO`
  >- (simp[is_truthy_inst_def] >> rpt strip_tac >>
      qpat_assum `!u x. MEM u (fn_insts g) /\ u.inst_opcode = ISZERO /\ _ /\ _ ==> x NOTIN flipped`
        (qspecl_then [`j`,`x`] mp_tac) >> simp[MEM_MAP] >> metis_tac[]) >>
  Cases_on `is_truthy_inst j.inst_opcode \/ j.inst_opcode = ASSIGN`
  >- (`out = [ao_resolve_iszero_inst targets j]` by
       (gvs[is_truthy_inst_def] >> gvs[ao_transform_inst_residual_singleton, MEM]) >>
      simp[ao_resolve_iszero_inst_fields]) >>
  `!x. MEM (Var x) (ao_resolve_iszero_inst targets j).inst_operands ==> x NOTIN truthy UNION flipped` by
    (mp_tac (Q.INST [`i` |-> `j`, `rest` |-> `p::rest`, `live` |-> `targets`] ao_place_inv_exact_reads) >> fs[]) >>
  rpt gen_tac >> strip_tac >> qpat_x_assum `MEM u out` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  rename1 `n < LENGTH out` >> qpat_x_assum `u = EL n out` SUBST_ALL_TAC >>
  mp_tac (INST [``j:num`` |-> ``n:num``, ``v:string`` |-> ``x:string``, ``inst:instruction`` |-> ``j:instruction``]
           algebraicOptChunkDominanceTheory.ao_transform_inst_chunk_use) >>
  qpat_x_assum `out = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> asm_simp_tac bool_ss [] >>
  disch_then (DISJ_CASES_THEN strip_assume_tac)
  >- (res_tac >> fs[]) >>
  `(EL n out).inst_opcode = ISZERO` by
    (Cases_on `out` >> Cases_on `n` >> fs[EVERY_EL] >> res_tac) >>
  simp[is_truthy_inst_def] >> metis_tac[]
QED

(* A put on the visited slot.  The new chunk is a place, whatever else the
   slot held; a variable that becomes truthy is an output of the visited
   instruction, with truthy uses only. *)
Theorem ao_put_place_inv_chunk:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\j. j.inst_id = SND (SND p)) (fn_insts g) = SOME j /\
  MEM bb f0.fn_blocks /\ MEM i bb.bb_instructions /\
  i.inst_id = j.inst_id /\
  g' = ao_put j.inst_id out g /\
  (!pre post.
     ao_waiting f0 (truthy UNION flipped) i (pre ++ [j] ++ post) ==>
     ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb i
       (pre ++ out ++ post)) /\
  (i.inst_opcode = ISZERO ==> out = [j]) /\
  truthy SUBSET truthy' /\
  (!x. x IN truthy' /\ x NOTIN truthy ==>
     MEM x i.inst_outputs /\ i.inst_opcode <> ISZERO /\
     !u. MEM u (fn_insts g') /\ MEM (Var x) u.inst_operands ==>
         is_truthy_inst u.inst_opcode) /\
  (!u x. MEM u out /\ MEM (Var x) u.inst_operands ==>
     (x IN truthy UNION flipped ==>
        is_truthy_inst u.inst_opcode \/ u.inst_opcode = ASSIGN) /\
     (u.inst_opcode = ISZERO ==> x NOTIN flipped)) /\
  (!u x. MEM u out /\ MEM x u.inst_outputs ==>
     MEM x j.inst_outputs \/ ~MEM x supply.irs_used_vars) /\
  fn_inst_ids_distinct g' /\ ssa_form g' /\
  set supply.irs_used_vars SUBSET set supply'.irs_used_vars /\
  ir_supply_inst_ok supply' /\ ir_supply_covers_fn supply' f0 /\
  ir_supply_covers_fn supply' g' ==>
  ao_place_inv ctx f0 s0 truthy' flipped rest g' supply' /\
  (* one list of bb's chunks as ao_place_inv asks, with i's chunk the waiting
     one after the put *)
  ?b chunks pre post.
       MEM (bb,b) (ZIP (f0.fn_blocks,g'.fn_blocks)) /\
       b.bb_instructions = FLAT chunks /\
       LIST_REL (\src c.
         ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb src c /\
         (MEM src.inst_id (MAP (SND o SND) rest) ==>
            ao_waiting f0 (truthy' UNION flipped) src c))
         bb.bb_instructions chunks /\
       ao_waiting f0 (truthy UNION flipped) i (pre ++ [j] ++ post) /\
       MEM (i,pre ++ out ++ post) (ZIP (bb.bb_instructions,chunks))
Proof
  strip_tac >>
  reverse conj_tac >-
    (drule venomInstTheory.FIND_MEM >> strip_tac >> drule venomInstTheory.FIND_P >> strip_tac >>
     qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
     qpat_assum `MEM bb f0.fn_blocks` (qx_choose_then `n` strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
     qpat_x_assum `bb = _` (assume_tac o SYM) >>
     qpat_assum `LIST_REL (\b0 b. ?chunks. _) _ _` (strip_assume_tac o BETA_RULE o ONCE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
     qpat_x_assum `!k. k < LENGTH f0.fn_blocks ==> ?chunks. _` (qspec_then `n` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >>
     rename1 `(EL n g.fn_blocks).bb_instructions = FLAT parts` >>
     qpat_assum `MEM i bb.bb_instructions` (qx_choose_then `m` strip_assume_tac o REWRITE_RULE [MEM_EL]) >> qpat_x_assum `i = _` (assume_tac o SYM) >>
     qpat_assum `LIST_REL _ bb.bb_instructions parts` (strip_assume_tac o BETA_RULE o ONCE_REWRITE_RULE [LIST_REL_EL_EQN]) >>
     qpat_assum `!k. k < LENGTH bb.bb_instructions ==> _` (fn th =>
       strip_assume_tac (REWRITE_RULE [ASSUME ``EL m bb.bb_instructions = i``]
         (MATCH_MP (Q.SPEC `m` th) (ASSUME ``m < LENGTH bb.bb_instructions``)))) >>
     `?owner. MEM owner (EL m parts) /\ owner.inst_id = i.inst_id /\ owner.inst_outputs = i.inst_outputs` by
       first_assum (ACCEPT_TAC o cj 6 o REWRITE_RULE [ao_place_def]) >>
     `!u. MEM u (EL m parts) ==> MEM u (fn_insts g)` by metis_tac[MEM_FLAT, MEM_fn_insts, EL_MEM] >>
     `MEM j (EL m parts)` by metis_tac[fn_insts_id_unique] >>
     `j.inst_id = SND (SND p)` by metis_tac[] >>
     `ao_waiting f0 (truthy UNION flipped) i (EL m parts)` by
       (qpat_assum `MEM i.inst_id _ ==> ao_waiting _ _ i _` mp_tac >> simp[]) >>
     qpat_assum `MEM j (EL m parts)` (qx_choose_then `pre` (qx_choose_then `post` assume_tac) o REWRITE_RULE [MEM_SPLIT]) >>
     `ALL_DISTINCT (MAP (\u. u.inst_id) (FLAT parts))` by metis_tac[fn_inst_ids_block_distinct, EL_MEM] >>
     `ALL_DISTINCT (MAP (\u. u.inst_id) bb.bb_instructions)` by metis_tac[fn_inst_ids_block_distinct] >>
     qabbrev_tac `cs = LUPDATE (pre ++ out ++ post) m parts` >>
     `LENGTH g'.fn_blocks = LENGTH f0.fn_blocks` by simp[ao_put_def] >>
     `LENGTH cs = LENGTH bb.bb_instructions` by simp[Abbr`cs`] >>
     `MEM (bb,EL n g'.fn_blocks) (ZIP (f0.fn_blocks,g'.fn_blocks))` by
       (simp[MEM_ZIP] >> qexists_tac `n` >> simp[]) >>
     `(EL n g'.fn_blocks).bb_instructions = FLAT cs` by
       (qpat_assum `g' = _` SUBST1_TAC >> simp[ao_put_def, Abbr`cs`, EL_MAP] >>
        mp_tac (Q.INST [`cs` |-> `parts`, `m` |-> `m`, `i` |-> `j`,
          `pre` |-> `pre`, `post` |-> `post`] ao_put_chunk) >> simp[]) >>
     `!k. k < LENGTH bb.bb_instructions /\ k <> m ==>
       ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb (EL k bb.bb_instructions) (EL k cs) /\
       (MEM (EL k bb.bb_instructions).inst_id (MAP (SND o SND) rest) ==>
        ao_waiting f0 (truthy' UNION flipped) (EL k bb.bb_instructions) (EL k cs))` by
       (gen_tac >> strip_tac >>
        `EL k cs = EL k parts` by simp[Abbr`cs`, EL_LUPDATE] >>
        qpat_assum `!q. q < LENGTH bb.bb_instructions ==> _` (fn th =>
          strip_assume_tac (MATCH_MP (Q.SPEC `k` th) (ASSUME ``k < LENGTH bb.bb_instructions``))) >>
        `!u. MEM u (EL k parts) ==> MEM u (fn_insts g')` by
          (rpt strip_tac >> `MEM u (EL k cs)` by metis_tac[] >>
           metis_tac[MEM_FLAT, MEM_fn_insts, EL_MEM]) >>
        `EL k bb.bb_instructions <> i` by
          (strip_tac >>
           qpat_assum `ALL_DISTINCT (MAP _ bb.bb_instructions)` (mp_tac o Q.SPECL [`k`, `m`] o REWRITE_RULE [EL_ALL_DISTINCT_EL_EQ]) >>
           simp[EL_MAP]) >>
        conj_tac >-
          (irule ao_place_more_truthy >> qexists_tac `truthy` >> simp[] >> rpt strip_tac
           >- (`MEM x i.inst_outputs` by metis_tac[] >>
               `EL k bb.bb_instructions = i` by
                 (irule venomWfPropsTheory.ssa_outputs_same_inst >>
                  simp[GSYM fn_insts_def] >> conj_tac
                  >- (qexists_tac `f0` >> fs[wf_ssa_def] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
                  qexists_tac `x` >> simp[]) >>
               metis_tac[]) >>
           metis_tac[]) >>
        strip_tac >>
        `ao_waiting f0 (truthy UNION flipped) (EL k bb.bb_instructions) (EL k parts)` by
          (qpat_assum `MEM (EL k bb.bb_instructions).inst_id _ ==> ao_waiting _ _ _ _` mp_tac >> simp[]) >>
        fs[ao_waiting_def, SUBSET_DEF] >> metis_tac[]) >>
     `~MEM i.inst_id (MAP (SND o SND) rest)` by metis_tac[ao_place_id_not_ahead] >>
     `EL m cs = pre ++ out ++ post` by simp[Abbr`cs`, EL_LUPDATE] >>
     `ao_waiting f0 (truthy UNION flipped) i (pre ++ [j] ++ post)` by
       (qpat_assum `EL m parts = _` (fn th =>
          qpat_assum `ao_waiting f0 (truthy UNION flipped) i (EL m parts)` (mp_tac o REWRITE_RULE [th])) >>
        REWRITE_TAC[GSYM APPEND_ASSOC, APPEND]) >>
     `ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb i (EL m cs)` by metis_tac[] >>
     `LIST_REL (\src c. ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb src c /\
        (MEM src.inst_id (MAP (SND o SND) rest) ==> ao_waiting f0 (truthy' UNION flipped) src c))
        bb.bb_instructions cs` by
       (simp[LIST_REL_EL_EQN] >> rpt strip_tac >>
        rename1 `k < LENGTH bb.bb_instructions` >> Cases_on `k = m` >> fs[] >> metis_tac[]) >>
     qexistsl_tac [`EL n g'.fn_blocks`, `cs`, `pre`, `post`] >>
     asm_simp_tac bool_ss [] >>
     simp[MEM_ZIP] >> conj_tac >- metis_tac[] >>
     qexists_tac `m` >> simp[]) >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `!u. MEM u (fn_insts g') <=>
    MEM u out \/ (MEM u (fn_insts g) /\ u.inst_id <> j.inst_id)` by
    (qpat_assum `MEM j (fn_insts g)`
       (strip_assume_tac o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
     drule_all (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND] ao_put_insts) >> strip_tac >>
     qpat_x_assum `fn_inst_ids_distinct g` mp_tac >>
     simp[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt,
          ALL_DISTINCT_APPEND, MEM_MAP, MEM_APPEND] >> metis_tac[]) >>
  simp[ao_place_inv_def, ao_fold_shape_def] >>
  rpt conj_tac
  >- (qpat_x_assum `g' = _` SUBST1_TAC >> simp[ao_put_labels])
  >- (rpt strip_tac >> metis_tac[])
  >- (qpat_x_assum `g' = _` SUBST1_TAC >>
      simp[ao_put_def, LIST_REL_MAP2])
  >- (gen_tac >> strip_tac >>
      rename1 `MEM old (fn_insts f0)` >>
      qpat_x_assum `!i. MEM i (fn_insts f0) /\ i.inst_opcode = ISZERO ==> _`
        (qspec_then `old` mp_tac) >> simp[] >> strip_tac >>
      rename1 `MEM keep (fn_insts g)` >>
      `DISJOINT truthy' (set keep.inst_outputs)` by
        (fs[DISJOINT_ALT] >> rpt strip_tac >>
         `x NOTIN truthy` by metis_tac[] >>
         `MEM x i.inst_outputs /\ i.inst_opcode <> ISZERO` by metis_tac[] >>
         `old = i` by
           (irule venomWfPropsTheory.ssa_outputs_same_inst >>
            simp[GSYM fn_insts_def] >> conj_tac
            >- (qexists_tac `f0` >> fs[wf_ssa_def] >> metis_tac[MEM_fn_insts]) >>
            qexists_tac `x` >> simp[]) >>
         gvs[]) >>
      qexists_tac `keep` >> simp[] >>
      Cases_on `keep.inst_id = j.inst_id` >> simp[] >>
      `keep = j /\ old = i` by metis_tac[fn_insts_id_unique, MEM_fn_insts] >>
      fs[])
  >- (rpt strip_tac >> fs[pred_setTheory.SUBSET_DEF] >> metis_tac[])
  >- (gen_tac >> strip_tac >>
      qpat_x_assum `!x. x IN flipped ==> _` (qspec_then `x` mp_tac) >>
      simp[] >> metis_tac[])
  >- (rpt strip_tac >> metis_tac[]) >>
  qpat_x_assum `g' = _` SUBST1_TAC >>
  simp[ao_put_def, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> rename1 `MEM (src,dst) _` >> simp[] >> strip_tac >>
  `MEM src f0.fn_blocks /\ MEM dst g.fn_blocks` by
    metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  rename1 `dst.bb_instructions = FLAT parts` >>
  qabbrev_tac `replace = (\u:instruction. if u.inst_id = j.inst_id then out else [u])` >>
  qexists_tac `MAP (\chunk. FLAT (MAP replace chunk)) parts` >>
  simp[Abbr `replace`, MAP_FLAT, rich_listTheory.FLAT_FLAT, MAP_MAP_o,
       combinTheory.o_DEF, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> rename1 `MEM (source,chunk) (ZIP (src.bb_instructions,parts))` >> simp[] >> strip_tac >>
  `MEM source src.bb_instructions /\ MEM chunk parts` by
    metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  `!u. MEM u chunk ==> MEM u (fn_insts g)` by
    metis_tac[MEM_FLAT, MEM_fn_insts] >>
  `?owner. MEM owner chunk /\ owner.inst_id = source.inst_id /\
            owner.inst_outputs = source.inst_outputs` by
    first_assum (ACCEPT_TAC o cj 6 o REWRITE_RULE [ao_place_def]) >>
  `!u. MEM u chunk /\ u.inst_id = j.inst_id ==> u = j` by metis_tac[fn_insts_id_unique] >>
  Cases_on `MEM j chunk`
  >- (`j.inst_id = source.inst_id` by
        (mp_tac (Q.INST [`b0` |-> `src`, `b` |-> `dst`, `cs` |-> `parts`,
            `i` |-> `source`, `c` |-> `chunk`, `rest` |-> `p::rest`] ao_place_inv_owner) >>
         impl_tac >- (asm_simp_tac bool_ss [] >> conj_tac
           >- (qpat_x_assum `LIST_REL _ src.bb_instructions parts` mp_tac >> simp[LIST_REL_EL_EQN] >>
               strip_tac >> simp[] >> rpt strip_tac >>
               qpat_x_assum `!k. k < LENGTH src.bb_instructions ==> _` (qspec_then `n` mp_tac) >>
               impl_tac >- fs[] >>
               disch_then (mp_tac o cj 6 o REWRITE_RULE [ao_place_def] o cj 1) >> metis_tac[]) >>
           simp[MEM_MAP] >> qexists_tac `i` >> simp[] >> metis_tac[MEM_fn_insts]) >>
         simp[]) >>
      `source = i /\ src = bb` by metis_tac[fn_insts_id_unique, MEM_fn_insts, inst_in_unique_block] >>
      `~MEM i.inst_id (MAP (SND o SND) rest)` by metis_tac[ao_place_id_not_ahead] >>
      `ao_waiting f0 (truthy UNION flipped) i chunk` by metis_tac[] >>
      qpat_x_assum `MEM j chunk` (qx_choose_then `pre` (qx_choose_then `post` assume_tac) o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
      `ALL_DISTINCT (MAP (\u. u.inst_id) chunk)` by
        (irule all_distinct_flat_map_member >> qexists_tac `parts` >>
         ONCE_REWRITE_TAC[GSYM MAP_FLAT] >> metis_tac[fn_inst_ids_block_distinct]) >>
      mp_tac (Q.INST [`cs` |-> `[chunk]`, `m` |-> `0`, `i` |-> `j`, `pre` |-> `pre`, `post` |-> `post`] ao_put_chunk) >>
      simp_tac bool_ss [LUPDATE_def, EL, HD, LENGTH, FLAT, APPEND, rich_listTheory.APPEND_NIL, prim_recTheory.LESS_0] >>
      impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >>
        qpat_assum `chunk = _` (fn th => REWRITE_TAC [th, GSYM APPEND_ASSOC, APPEND])) >>
      disch_then (fn put => qpat_assum `chunk = _` (fn cut =>
        REWRITE_TAC [cut, REWRITE_RULE [GSYM APPEND_ASSOC, APPEND] put])) >>
      REWRITE_TAC [ASSUME ``source = (i:instruction)``, ASSUME ``src = (bb:basic_block)``] >>
      conj_tac >- (qpat_assum `!pre post. ao_waiting _ _ i _ ==> _` (qspecl_then [`pre`, `post`] mp_tac) >>
        qpat_assum `chunk = _` (fn th =>
        qpat_assum `ao_waiting _ _ i chunk` (mp_tac o REWRITE_RULE [th, GSYM APPEND_ASSOC, APPEND])) >>
        REWRITE_TAC[GSYM APPEND_ASSOC, APPEND] >> metis_tac[]) >>
      qpat_assum `~MEM i.inst_id _` (mp_tac o REWRITE_RULE [combinTheory.o_DEF]) >> simp_tac bool_ss []) >>
  `!u. MEM u chunk ==> u.inst_id <> j.inst_id` by metis_tac[] >>
  `!xs. ~MEM j.inst_id (MAP (\u. u.inst_id) xs) ==>
        FLAT (MAP (\u. if u.inst_id = j.inst_id then out else [u]) xs) = xs` by
    (Induct >> simp[]) >>
  qpat_x_assum `!xs. ~MEM _ _ ==> _` (qspec_then `chunk` mp_tac) >>
  impl_tac >- (simp_tac (srw_ss()) [MEM_MAP] >> metis_tac[]) >> disch_then SUBST1_TAC >> conj_tac
  >- (irule ao_place_more_truthy >> qexists_tac `truthy` >> simp[] >> rpt strip_tac
      >- (`MEM x i.inst_outputs` by metis_tac[] >>
          `source = i` by
            (irule venomWfPropsTheory.ssa_outputs_same_inst >>
             simp[GSYM fn_insts_def] >> conj_tac
             >- (qexists_tac `f0` >> fs[wf_ssa_def] >> metis_tac[MEM_fn_insts]) >>
             qexists_tac `x` >> simp[]) >>
          metis_tac[]) >>
      metis_tac[]) >>
  fs[ao_waiting_def, SUBSET_DEF] >> metis_tac[]
QED

Theorem ao_put_place_inv = cj 1 ao_put_place_inv_chunk

(* ===== One instruction against its rewrite ===== *)

(* The instruction i of f0 at s against i resolved at t.  A truthy reader needs
   only that its variables are zero together. *)
Theorem ao_resolve_inst_step:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE /\
  (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) /\
  ao_source_prefix ctx f0 s0 n k F s /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  inst = ao_resolve_iszero_inst
           (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i /\
  ao_same_frame s t /\
  (!x. MEM (Var x) inst.inst_operands ==>
     ao_main_lookup (~is_truthy_inst i.inst_opcode)
       (lookup_var x s) (lookup_var x t)) /\
  (!e. step_inst k ctx i s <> Error e) ==>
  lift_result
    (\s' t'. ao_same_frame s' t' /\
       !x. MEM x i.inst_outputs ==> lookup_var x s' = lookup_var x t')
    (execution_equiv UNIV) (execution_equiv UNIV)
    (step_inst k ctx i s) (step_inst k ctx inst t)
Proof
  strip_tac >>
  `MEM bb f0.fn_blocks /\ MEM i bb.bb_instructions` by
    (conj_tac >- metis_tac[lookup_block_MEM] >> fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_fn_insts] >>
  `i.inst_opcode <> PHI` by
    (strip_tac >> qpat_x_assum `!e. step_inst _ _ _ _ <> Error e` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs]) >>
  `(s with <|vs_vars := t.vs_vars; vs_inst_idx := t.vs_inst_idx|>) = t` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def,
       stateFrameTheory.execution_frame_def, venom_state_component_equality] >>
  `s.vs_labels = t.vs_labels` by
    (qpat_assum `s with <|vs_vars := _; vs_inst_idx := _|> = _`
       (mp_tac o AP_TERM ``\u:venom_state. u.vs_labels``) >> simp[]) >>
  qabbrev_tac `live = ao_live_targets dfg (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `r = ao_resolve_iszero_op live i.inst_opcode` >>
  `!op. MEM op inst.inst_operands ==>
     ao_main_lookup (~is_truthy_inst i.inst_opcode) (eval_operand op s) (eval_operand op t)` by
    (Cases >> simp[eval_operand_def] >> strip_tac >>
     rename1 `FLOOKUP t.vs_labels l` >> Cases_on `FLOOKUP t.vs_labels l` >> simp[]) >>
  `!a w. MEM a i.inst_operands /\ eval_operand a s = SOME w ==>
     ?z. eval_operand (r a) t = SOME z /\
         (if is_truthy_inst i.inst_opcode then (z = 0w <=> w = 0w) else z = w)` by
    (Cases >> simp[Abbr `r`] >> rpt strip_tac
     >- fs[ao_resolve_iszero_op_def, eval_operand_def]
     >- (rename1 `eval_operand (Var v) s = SOME w` >>
     `?b. eval_operand (ao_resolve_iszero_op live i.inst_opcode (Var v)) s = SOME b /\
          (if is_truthy_inst i.inst_opcode then (b = 0w <=> w = 0w) else b = w)` by
       (irule ao_resolve_value >> simp[Abbr `live`] >>
        qexistsl_tac [`bb`, `ctx`, `dfg`, `f0`, `k`, `n`, `s0`, `v`] >>
        fs[eval_operand_def] >> first_assum ACCEPT_TAC) >>
     qpat_x_assum `!op. MEM op inst.inst_operands ==> _`
       (qspec_then `ao_resolve_iszero_op live i.inst_opcode (Var v)` mp_tac) >>
     simp[ao_resolve_iszero_inst_def, MEM_MAP] >>
     impl_tac >- metis_tac[] >>
     Cases_on `is_truthy_inst i.inst_opcode` >> simp[ao_main_lookup_def] >> metis_tac[]) >>
     fs[ao_resolve_iszero_op_def, eval_operand_def] >> qexists_tac `w` >> fs[] >> metis_tac[]) >>
  `!v. MEM (Var v) i.inst_operands ==> def_available_at f0 bb (SOME i) v` by
    (fs[wf_ssa_def, def_dominates_uses_def] >> metis_tac[]) >>
  `!a v. MEM a i.inst_operands /\ r a = Var v ==> def_available_at f0 bb (SOME i) v` by
    (rpt strip_tac >> irule ao_live_resolved_available >> simp[] >>
     qexistsl_tac [`dfg`, `a`, `i.inst_opcode`] >> fs[Abbr `r`, Abbr `live`] >> metis_tac[]) >>
  `!v. def_available_at f0 bb (SOME i) v ==> ~MEM v i.inst_outputs` by
    metis_tac[algebraicOptFreshnessProofsTheory.ao_ssa_producer_operand_not_output] >>
  qabbrev_tac `erase = \u:venom_state.
    u with vs_vars := DRESTRICT u.vs_vars (COMPL (set i.inst_outputs))` >>
  `!u x. lookup_var x (erase u) =
     if MEM x i.inst_outputs then NONE else lookup_var x u` by
    (simp[Abbr `erase`, lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT] >> rpt gen_tac >> Cases_on `MEM x i.inst_outputs` >> simp[]) >>
  qabbrev_tac `R = \u v. state_equiv UNIV u v /\
    !x. MEM x i.inst_outputs /\ lookup_var x v <> NONE ==>
        lookup_var x u = lookup_var x v` >>
  `execEquivParamDefs$valid_state_rel R (execution_equiv UNIV)` by
    (simp_tac bool_ss [Abbr `R`] >>
     mp_tac (Q.SPEC `UNIV` execEquivParamPropsTheory.state_equiv_execution_equiv_valid_state_rel) >>
     simp_tac bool_ss [execEquivParamDefsTheory.valid_state_rel_def] >>
     strip_tac >> rpt conj_tac >> rpt strip_tac
     >- (qpat_x_assum `lookup_var _ (update_var _ _ _) <> NONE` mp_tac >>
         simp[lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
         IF_CASES_TAC >> simp[] >> strip_tac >>
         qpat_x_assum `!x. MEM x i.inst_outputs /\ _ ==> _` (qspec_then `x'` mp_tac) >>
         simp[lookup_var_def])
     >- (qpat_assum `!s1 s2 t1 t2. _ ==> state_equiv UNIV t1 t2` irule >>
         asm_simp_tac bool_ss [] >> qexistsl_tac [`u`, `v`] >> asm_simp_tac bool_ss [])
     >- (qpat_x_assum `lookup_var _ v' <> NONE` mp_tac >>
         qpat_x_assum `!x. MEM x i.inst_outputs /\ _ ==> _` (qspec_then `x` mp_tac) >>
         simp[lookup_var_def])
     >- (qpat_assum `!s1 s2 t1 t2. _ ==> execution_equiv UNIV t1 t2` irule >>
         asm_simp_tac bool_ss [] >> qexistsl_tac [`s1`, `s2`] >> asm_simp_tac bool_ss [])) >>
  qabbrev_tac `G = \a b. ao_same_frame a b /\
    !x. MEM x i.inst_outputs ==> lookup_var x a = lookup_var x b` >>
  `!j u. inst_wf j /\ j.inst_opcode <> PHI /\ j.inst_outputs = i.inst_outputs /\
        (!x. MEM (Var x) j.inst_operands ==> ~MEM x i.inst_outputs) ==>
     lift_result G (execution_equiv UNIV) (execution_equiv UNIV)
       (step_inst k ctx j u) (step_inst k ctx j (erase u))` by
    (rpt strip_tac >>
     `R u (erase u)` by
       (simp_tac bool_ss [Abbr `R`] >> conj_tac
        >- simp[Abbr `erase`, state_equiv_frame, stateFrameTheory.state_frame_def] >>
        simp[] >> gen_tac >> Cases_on `MEM x i.inst_outputs` >> simp[]) >>
     qspecl_then [`R`, `execution_equiv UNIV`, `k`, `ctx`, `j`, `u`, `erase u`] mp_tac
       execEquivParamPropsTheory.step_inst_preserves_R >>
     impl_tac >- (asm_simp_tac bool_ss [] >> rpt strip_tac >> simp[]) >>
     Cases_on `step_inst k ctx j u` >> Cases_on `step_inst k ctx j (erase u)` >>
     simp[lift_result_def, Abbr `R`, Abbr `G`] >> strip_tac >> conj_tac
     >- fs[ao_same_frame_def, state_equiv_def] >>
     rpt strip_tac >>
     `~is_terminator j.inst_opcode` by metis_tac[venomExecProofsTheory.terminator_no_outputs, MEM] >>
     drule_all venomExecPropsTheory.step_inst_fdom >> strip_tac >>
     fs[lookup_var_def, finite_mapTheory.FLOOKUP_DEF]) >>
  `inst.inst_outputs = i.inst_outputs /\ inst.inst_opcode = i.inst_opcode /\ inst_wf inst` by
    (asm_simp_tac bool_ss [ao_resolve_iszero_inst_fields] >>
     simp[Abbr `live`, ao_live_resolved_wf]) >>
  `!a. MEM a i.inst_operands ==>
        eval_operand a (erase s) = eval_operand a s /\
        eval_operand (r a) (erase t) = eval_operand (r a) t` by
    (rpt strip_tac >>
     `!op u. (!v. op = Var v ==> ~MEM v i.inst_outputs) ==>
            eval_operand op (erase u) = eval_operand op u` by
       (Cases >> simp[] >> simp[Abbr `erase`, eval_operand_def, GSYM lookup_var_def]) >>
     first_x_assum irule >> metis_tac[]) >>
  `lift_result G (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx i s) (step_inst k ctx i (erase s))` by
    (first_x_assum irule >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `lift_result G (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx inst t) (step_inst k ctx inst (erase t))` by
    (qpat_assum `!j u. _ ==> lift_result G _ _ _ _` irule >>
     asm_simp_tac bool_ss [] >>
     qpat_assum `inst = _` (fn th => ONCE_REWRITE_TAC[th]) >>
     simp[ao_resolve_iszero_inst_def, MEM_MAP, Abbr `r`] >>
     metis_tac[]) >>
  `!e. step_inst k ctx i (erase s) <> Error e` by
    (Cases_on `step_inst k ctx i s` >> Cases_on `step_inst k ctx i (erase s)` >>
     fs[lift_result_def]) >>
  `lift_result G (execution_equiv UNIV) (execution_equiv UNIV)
     (step_inst k ctx i (erase s)) (step_inst k ctx inst (erase t))` suffices_by
    (strip_tac >> qpat_x_assum `inst = _` kall_tac >>
     `!a b c d. G a b /\ G b c /\ G d c ==> G a d` by
       (simp_tac bool_ss [Abbr `G`, ao_same_frame_def, state_equiv_def, execution_equiv_def,
                         stateFrameTheory.execution_frame_updates, IN_UNIV,
                         venom_state_accfupds, combinTheory.K_THM] >>
        rpt strip_tac >> metis_tac[]) >>
     Cases_on `step_inst k ctx i s` >> fs[] >>
     Cases_on `step_inst k ctx i (erase s)` >> fs[lift_result_def] >>
     Cases_on `step_inst k ctx inst (erase t)` >> fs[lift_result_def] >>
     Cases_on `step_inst k ctx inst t` >> fs[lift_result_def]
     >- (qpat_assum `Abbrev (G = _)`
           (fn th => ONCE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
         metis_tac[]) >>
     metis_tac[stateEquivProofsTheory.execution_equiv_sym,
               stateEquivProofsTheory.execution_equiv_trans]) >>
  qabbrev_tac `a = erase s` >> qabbrev_tac `b = erase t` >>
  qabbrev_tac `empty = f0 with fn_blocks := []` >>
  `(a with <|vs_vars := b.vs_vars; vs_inst_idx := b.vs_inst_idx|>) = b` by
    fs[Abbr `a`, Abbr `b`, Abbr `erase`, venom_state_component_equality] >>
  `!u v. (u with <|vs_vars := v.vs_vars; vs_inst_idx := v.vs_inst_idx|>) = v ==>
        ao_same_frame u v /\ execution_equiv UNIV u v` by
    (rpt gen_tac >> disch_then (SUBST1_TAC o SYM) >> simp[ao_same_frame_def, state_equiv_def, execution_equiv_def]) >>
  `!u v. ao_main_observations empty (set i.inst_outputs) u v <=>
         !x. MEM x i.inst_outputs ==> lookup_var x u = lookup_var x v` by
    simp[Abbr `empty`, ao_main_observations_def, ao_main_exact_def, ao_main_lookup_def, fn_insts_def, fn_insts_blocks_def] >>
  `ao_main_observations empty (set i.inst_outputs) a b` by
    (qpat_assum `!u v. ao_main_observations _ _ u v <=> _` (fn th => ONCE_REWRITE_TAC[th]) >>
     simp_tac bool_ss [Abbr `a`, Abbr `b`] >> simp[]) >>
  `!op w. MEM op i.inst_operands /\ eval_operand op a = SOME w ==>
     ?z. eval_operand (r op) b = SOME z /\
         (if is_truthy_inst i.inst_opcode then (z = 0w <=> w = 0w) else z = w)` by
    (simp_tac bool_ss [Abbr `a`, Abbr `b`] >> metis_tac[]) >>
  Cases_on `is_truthy_inst i.inst_opcode` >- suspend "truthy" >>
  `!op w. MEM op i.inst_operands /\ eval_operand op a = SOME w ==> eval_operand (r op) b = SOME w` by metis_tac[] >>
  Cases_on `i.inst_opcode = INVOKE` >- suspend "invoke" >>
  Cases_on `MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; BALANCE; EXTCODESIZE]` >- suspend "scalar" >>
  `~MEM i.inst_opcode [PHI; INVOKE; JNZ; ASSERT; ASSERT_UNREACHABLE] /\ i.inst_opcode <> ISZERO` by
    fs[MEM, is_truthy_inst_def] >>
  `~MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ; GT; LT; SGT; SLT; ISZERO; BALANCE; EXTCODESIZE]` by fs[MEM] >>
  qpat_x_assum `!op w. _ ==> eval_operand (r op) b = SOME w` mp_tac >>
  simp_tac bool_ss [Abbr `r`] >> strip_tac >>
  `!e. step_inst_base i a <> Error e` by metis_tac[step_inst_non_invoke] >>
  qpat_x_assum `inst = _` SUBST1_TAC >>
  asm_simp_tac bool_ss [step_inst_non_invoke, ao_resolve_iszero_inst_fields] >>
  drule_all algebraicOptMainResidualStepProofsTheory.ao_main_residual_exact_base >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  irule passSimulationPropsTheory.lift_result_weaken >>
  goal_assum (drule_at Any) >>
  simp[Abbr `G`] >> metis_tac[]
QED

(* The PHI i of f0 read at the block entry s against i resolved at t.  The
   operand clause is ao_resolve_inst_step's; a PHI is not truthy, so it says the
   variables are equal. *)
Theorem ao_resolve_phi_step:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  s0.vs_prev_bb = NONE /\
  (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) /\
  ao_source_prefix ctx f0 s0 n k T s /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  MEM i bb.bb_instructions /\ i.inst_opcode = PHI /\
  inst = ao_resolve_iszero_inst
           (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) i /\
  ao_same_frame s t /\
  (!x. MEM (Var x) inst.inst_operands ==>
     ao_main_lookup (~is_truthy_inst i.inst_opcode)
       (lookup_var x s) (lookup_var x t)) /\
  eval_one_phi s i = SOME (out,u) ==>
  eval_one_phi t inst = SOME (out,u)
Proof
  strip_tac >> qpat_x_assum `eval_one_phi s i = _` mp_tac >>
  simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, lookup_block_MEM] >>
  `phi_well_formed i.inst_operands` by metis_tac[cfgNormBaseTheory.inst_wf_phi_well_formed] >>
  `t.vs_prev_bb = SOME prev /\ s.vs_labels = t.vs_labels` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def] >>
  qabbrev_tac `r = ao_resolve_iszero_op (ao_live_targets dfg (ao_compute_fn_iszero_targets f0)) PHI` >>
  `resolve_phi prev inst.inst_operands = SOME (r val_op)` by
    (mp_tac (Q.SPECL [`i.inst_operands`, `r`, `prev`] ao_resolve_phi_map) >>
     simp[Abbr `r`, ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def]) >>
  `eval_operand (r val_op) s = SOME u` by
    (Cases_on `val_op` >- fs[Abbr `r`, ao_resolve_iszero_op_def]
     >~ [`Label _`] >- fs[Abbr `r`, ao_resolve_iszero_op_def] >>
     rename1 `resolve_phi prev i.inst_operands = SOME (Var v)` >>
     mp_tac (Q.INST [`ctx` |-> `ctx`, `f0` |-> `f0`, `s0` |-> `s0`, `s` |-> `s`, `i` |-> `i`, `bb` |-> `bb`,
       `n` |-> `n`, `k` |-> `k`, `pred` |-> `prev`, `a` |-> `u`, `x` |-> `v`,
       `op` |-> `r (Var v)`] ao_resolve_value) >>
     fs[Abbr `r`, eval_operand_def, is_truthy_inst_def] >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `MEM (r val_op) inst.inst_operands` by metis_tac[execEquivParamBaseTheory.resolve_phi_MEM] >>
  `!x. MEM (Var x) inst.inst_operands ==> lookup_var x s = lookup_var x t` by
    (qpat_assum `!x. _ ==> ao_main_lookup _ _ _` mp_tac >>
     SIMP_TAC (srw_ss()) [ASSUME ``i.inst_opcode = PHI``, is_truthy_inst_def, ao_main_lookup_def]) >>
  `eval_operand (r val_op) t = SOME u` by
    (Cases_on `r val_op` >> fs[eval_operand_def] >> metis_tac[]) >>
  qpat_x_assum `inst = ao_resolve_iszero_inst _ i` SUBST_ALL_TAC >>
  fs[eval_one_phi_def, ao_resolve_iszero_inst_def, Abbr `r`, ASSUME ``i.inst_opcode = PHI``]
QED
Resume ao_resolve_inst_step[invoke]:
  `!name ops. decode_invoke i = SOME (name,ops) ==>
    ?ops'. decode_invoke inst = SOME (name,ops') /\
           !args. eval_operands ops a = SOME args ==> eval_operands ops' b = SOME args` by
    (rpt strip_tac >> qexists_tac `MAP r ops` >>
     `i.inst_operands = Label name :: ops` by
       (qpat_x_assum `decode_invoke i = _` mp_tac >>
        Cases_on `i.inst_operands` >> simp[decode_invoke_def] >>
        Cases_on `h` >> simp[decode_invoke_def]) >>
     conj_tac
     >- (qpat_assum `inst = _` (fn th => ONCE_REWRITE_TAC[th]) >>
         simp[decode_invoke_def, ao_resolve_iszero_inst_def, Abbr `r`, ao_resolve_iszero_op_def]) >>
     rpt strip_tac >> irule algebraicOptMainCallProofsTheory.ao_main_eval_operands_map >>
     qexists_tac `a` >> simp[] >> metis_tac[MEM]) >>
  `inst.inst_opcode = INVOKE` by metis_tac[] >>
  drule_all algebraicOptMainCallProofsTheory.ao_main_invoke_transfer >>
  disch_then (qspecl_then [`k`, `ctx`] mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >>
  irule passSimulationPropsTheory.lift_result_weaken >>
  goal_assum (drule_at Any) >> simp[Abbr `G`] >> metis_tac[]
QED
Resume ao_resolve_inst_step[scalar]:
  `inst.inst_operands = MAP r i.inst_operands` by simp[ao_resolve_iszero_inst_def, Abbr `r`] >>
  `a.vs_accounts = b.vs_accounts` by
    (qpat_assum `a with <|vs_vars := _; vs_inst_idx := _|> = b`
       (mp_tac o AP_TERM ``\u:venom_state. u.vs_accounts``) >> simp[]) >>
  `!e. step_inst_base i a <> Error e` by metis_tac[step_inst_non_invoke] >>
  `!x w. i.inst_outputs = [x] ==> G (update_var x w a) (update_var x w b)` by
    (rpt strip_tac >> qpat_assum `a with <|vs_vars := _; vs_inst_idx := _|> = b`
       (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     simp[Abbr `G`, ao_same_frame_def, state_equiv_def, execution_equiv_def,
          lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `!f. (!e. exec_pure2 f i a <> Error e) ==>
      ?x w. i.inst_outputs = [x] /\ exec_pure2 f i a = OK (update_var x w a) /\
            exec_pure2 f inst b = OK (update_var x w b)` by
    (gen_tac >> strip_tac >>
     `?p q x u v. i.inst_operands = [p;q] /\ i.inst_outputs = [x] /\
          eval_operand p a = SOME u /\ eval_operand q a = SOME v` by
       (Cases_on `exec_pure2 f i a` >> fs[] >>
        qpat_x_assum `exec_pure2 _ _ _ = _` mp_tac >>
        simp_tac bool_ss [exec_pure2_def, AllCaseEqs(), exec_result_distinct, exec_result_11, pairTheory.PAIR_EQ] >> strip_tac >> simp[]) >>
     `eval_operand (r p) b = SOME u /\ eval_operand (r q) b = SOME v` by metis_tac[MEM] >>
     asm_simp_tac (srw_ss()) [exec_pure2_def] >> qexists_tac `f u v` >> simp[]) >>
  `!f. (!w. (f:bytes32 -> venom_state -> bytes32) w a = f w b) /\
       (!e. exec_read1 f i a <> Error e) ==>
      ?x z. i.inst_outputs = [x] /\ exec_read1 f i a = OK (update_var x z a) /\
            exec_read1 f inst b = OK (update_var x z b)` by
    (gen_tac >> strip_tac >>
     `?p x u. i.inst_operands = [p] /\ i.inst_outputs = [x] /\ eval_operand p a = SOME u` by
       (Cases_on `exec_read1 f i a` >> fs[] >>
        qpat_x_assum `exec_read1 _ _ _ = _` mp_tac >>
        simp_tac bool_ss [exec_read1_def, AllCaseEqs(), exec_result_distinct, exec_result_11, pairTheory.PAIR_EQ] >> strip_tac >> simp[]) >>
     `eval_operand (r p) b = SOME u` by metis_tac[MEM] >>
     asm_simp_tac (srw_ss()) [exec_read1_def] >> qexists_tac `f u a` >> simp[]) >>
  `?x w. i.inst_outputs = [x] /\ step_inst_base i a = OK (update_var x w a) /\
        step_inst_base inst b = OK (update_var x w b)` by
    (qpat_x_assum `inst = _` kall_tac >>
     qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     pure_rewrite_tac[MEM] >> strip_tac >>
     qpat_assum `i.inst_opcode = _` (fn opc =>
       qpat_assum `!e. step_inst_base i a <> Error e`
         (assume_tac o SIMP_RULE bool_ss [opc, step_inst_base_opcode_eqs])) >>
     asm_simp_tac bool_ss [step_inst_base_opcode_eqs] >> first_assum MATCH_MP_TAC >> simp[]) >>
  asm_simp_tac bool_ss [step_inst_non_invoke, lift_result_def]
QED
Resume ao_resolve_inst_step[truthy]:
  `i.inst_opcode <> INVOKE /\ inst.inst_opcode <> INVOKE` by fs[is_truthy_inst_def] >>
  `?op yes no. i.inst_operands =
      if i.inst_opcode = JNZ then [op; Label yes; Label no] else [op]` by
    (qpat_assum `inst_wf i` mp_tac >> fs[is_truthy_inst_def, inst_wf_def, LENGTH_EQ_NUM_compute] >>
     metis_tac[]) >>
  `?w. eval_operand op a = SOME w` by
    (Cases_on `eval_operand op a` >> simp[] >>
     qpat_x_assum `!e. step_inst k ctx i a <> Error e` mp_tac >>
     fs[is_truthy_inst_def, step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure1_def]) >>
  `MEM op i.inst_operands` by (Cases_on `i.inst_opcode = JNZ` >> simp[]) >>
  `?z. eval_operand (r op) b = SOME z /\ (z = 0w <=> w = 0w)` by metis_tac[] >>
  qpat_assum `inst.inst_opcode <> INVOKE` (fn dst =>
    qpat_assum `i.inst_opcode <> INVOKE` (fn src =>
      simp_tac bool_ss [step_inst_non_invoke, src, dst])) >>
  Cases_on `i.inst_opcode = ISZERO`
  >- (`?x. i.inst_outputs = [x]` by fs[inst_wf_def, LENGTH_EQ_NUM_compute] >>
      `inst.inst_operands = [r op]` by simp[ao_resolve_iszero_inst_def, Abbr `r`] >>
      qpat_x_assum `inst = _` kall_tac >>
      asm_simp_tac (srw_ss()) [step_inst_base_opcode_eqs, exec_pure1_def, lift_result_def, Abbr `G`] >>
      qpat_assum `a with <|vs_vars := _; vs_inst_idx := _|> = b`
        (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
      simp[ao_same_frame_def, state_equiv_def, execution_equiv_def,
           lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `i.inst_outputs = []` by
    (fs[is_truthy_inst_def] >> fs[inst_wf_def]) >>
  `step_inst_base inst b =
    if i.inst_opcode = JNZ then OK (jump_to (if w = 0w then no else yes) b)
    else if w <> 0w then OK b
    else if i.inst_opcode = ASSERT then Abort Revert_abort (revert_state (set_returndata [] b))
    else Abort ExHalt_abort (halt_state (set_returndata [] b))` by
    (qpat_assum `inst = _` (fn th => ONCE_REWRITE_TAC[th]) >>
     irule algebraicOptMainControlProofsTheory.ao_resolved_control_base >>
     simp[] >> conj_tac >- (qexistsl_tac [`op`, `z`] >> fs[Abbr `r`]) >> fs[is_truthy_inst_def]) >>
  qpat_assum `step_inst_base inst b = _` (fn th => ONCE_REWRITE_TAC[th]) >>
  qpat_assum `a with <|vs_vars := _; vs_inst_idx := _|> = b`
    (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  Cases_on `w = 0w` >> gvs[is_truthy_inst_def, step_inst_base_opcode_eqs, lift_result_def, Abbr `G`,
    ao_same_frame_def, state_equiv_def, execution_equiv_def, jump_to_def,
    revert_state_def, halt_state_def, set_returndata_def]
QED
Finalise ao_resolve_inst_step

(* The peephole's chunk at t against i at s, for every rule but a comparator's:
   shift, signextend, exp, addsub, and, muldiv, eq exact, and or exact but for
   its rewrite to one, whose uses in dfg are all truthy.  dfg0 and dfg are any
   DFGs, of no run; t agrees with s on what the chunk reads. *)
Triviality ao_peephole_replay_inst:
  !i D k ctx s t s1.
    is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
    i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI /\
    ao_same_frame s t /\
    (!x. x NOTIN D ==> lookup_var x s = lookup_var x t) /\
    (!x. MEM (Var x) i.inst_operands ==> x NOTIN D) /\
    step_inst k ctx i s = OK s1 ==>
    ?t1. step_inst k ctx i t = OK t1 /\
         ao_same_frame s1 t1 /\
         !x. x NOTIN D DIFF set i.inst_outputs ==>
             lookup_var x s1 = lookup_var x t1
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac `r = t with vs_inst_idx := s.vs_inst_idx` >>
  `state_equiv D s r` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def,
       lookup_var_def, Abbr`r`] >>
  drule_all_then strip_assume_tac passSharedFrameTheory.step_inst_transfer_via_equiv >>
  rename1 `step_inst k ctx i r = OK r1` >>
  `step_inst_base i s = OK s1 /\ step_inst_base i r = OK r1` by
    metis_tac[step_inst_non_invoke] >>
  `!op. MEM op i.inst_operands ==> eval_operand op s = eval_operand op r` by
    (Cases >> fs[eval_operand_def, state_equiv_def, execution_equiv_def,
                 stateFrameTheory.execution_frame_def, venom_state_component_equality]) >>
  `!x. MEM x i.inst_outputs ==> lookup_var x s1 = lookup_var x r1` by
    (mp_tac (Q.SPECL [`i`,`s`,`r`,`s1`,`r1`]
       passSharedTransferTheory.step_inst_base_effect_free_output_determined_vars) >>
     fs[state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def,
        venom_state_component_equality]) >>
  mp_tac (Q.SPECL [`k`,`ctx`,`i`,`t`,`s.vs_inst_idx`]
    singleUseExpansionSupplySimTheory.sue_step_inst_idx_norm) >>
  Cases_on `step_inst k ctx i t` >>
  gvs[Abbr`r`, instIdxIndepTheory.exec_result_map_def] >>
  strip_tac >>
  fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, lookup_var_def,
     stateFrameTheory.execution_frame_def, venom_state_component_equality] >>
  metis_tac[]
QED

Triviality ao_peephole_replay_chunk:
  !out D k ctx s t s1.
    EVERY (\i. is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI) out /\
    ao_same_frame s t /\
    (!x. x NOTIN D ==> lookup_var x s = lookup_var x t) /\
    (!j x. j < LENGTH out /\ x IN D /\
       MEM (Var x) (EL j out).inst_operands ==>
       ?h. h < j /\ MEM x (EL h out).inst_outputs) /\
    ao_cmp_exec_chunk k ctx out s = OK s1 ==>
    ?t1. ao_cmp_exec_chunk k ctx out t = OK t1 /\
         ao_same_frame s1 t1 /\
         !x. (x NOTIN D \/ EXISTS (\i. MEM x i.inst_outputs) out) ==>
             lookup_var x s1 = lookup_var x t1
Proof
  Induct >- simp[ao_cmp_exec_chunk_def] >>
  rpt gen_tac >> strip_tac >>
  rename1 `EVERY _ (i::rest)` >>
  `!x. MEM (Var x) i.inst_operands ==> x NOTIN D` by
    (rpt strip_tac >>
     first_x_assum (qspecl_then [`0`,`x`] mp_tac) >> simp[]) >>
  fs[ao_cmp_exec_chunk_def, CaseEq"exec_result"] >>
  rename1 `step_inst k ctx i s = OK s2` >>
  drule_all_then strip_assume_tac ao_peephole_replay_inst >>
  rename1 `step_inst k ctx i t = OK t2` >>
  qabbrev_tac `sn = s2 with vs_inst_idx := SUC s.vs_inst_idx` >>
  qabbrev_tac `tn = t2 with vs_inst_idx := SUC t.vs_inst_idx` >>
  qabbrev_tac `D' = D DIFF set i.inst_outputs` >>
  `ao_same_frame sn tn /\
   (!x. x NOTIN D' ==> lookup_var x sn = lookup_var x tn)` by
    fs[Abbr`sn`, Abbr`tn`, lookup_var_def, ao_same_frame_def,
       state_equiv_def, execution_equiv_def] >>
  `!j x. j < LENGTH rest /\ x IN D' /\
         MEM (Var x) (EL j rest).inst_operands ==>
         ?h. h < j /\ MEM x (EL h rest).inst_outputs` by
    (rpt strip_tac >>
     qpat_x_assum `!j x. _ ==> ?h. h < j /\ MEM x (EL h (i::rest)).inst_outputs`
       (qspecl_then [`SUC j`,`x`] mp_tac) >>
     fs[Abbr`D'`] >> strip_tac >>
     rename1 `h < SUC j` >> Cases_on `h` >> fs[] >>
     metis_tac[]) >>
  qpat_x_assum `!D k ctx s t s1. _ ==> ?t1. ao_cmp_exec_chunk k ctx rest t = OK t1 /\ _`
    (qspecl_then [`D'`,`k`,`ctx`,`sn`,`tn`,`s1`] mp_tac) >>
  simp[] >> strip_tac >>
  rename1 `ao_cmp_exec_chunk k ctx rest tn = OK t1` >>
  qexists_tac `t1` >> simp[ao_cmp_exec_chunk_def] >>
  fs[Abbr`D'`] >> metis_tac[]
QED

Triviality ao_peephole_emits_scalar:
  !p x dfg ra lbl idx fr.
    MEM p.inst_opcode
      [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
       Div; SDIV; Mod; SMOD; OR; EQ] /\ p.inst_outputs = [x] ==>
    EVERY (\i. is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI)
      (ao_peephole_inst dfg ra lbl idx fr p) /\
    EXISTS (\i. MEM x i.inst_outputs) (ao_peephole_inst dfg ra lbl idx fr p)
Proof
  rpt gen_tac >> strip_tac >>
  qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
  fs[ao_peephole_inst_def, ao_opt_shift_def, ao_opt_signextend_def,
     ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def, ao_opt_muldiv_def,
     ao_opt_or_def, ao_opt_eq_def] >>
  rpt CASE_TAC >> gvs[is_effect_free_op_def, is_terminator_def] >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  gvs[is_effect_free_op_def, is_terminator_def]
QED

Triviality ao_peephole_post_flip:
  !xs.
    (EVERY (\i. is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI)
      (ao_post_flip_result xs) <=>
     EVERY (\i. is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
       i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI) xs) /\
    (!x. EXISTS (\i. MEM x i.inst_outputs) (ao_post_flip_result xs) <=>
         EXISTS (\i. MEM x i.inst_outputs) xs)
Proof
  Induct >> simp[ao_post_flip_result_def] >>
  Cases_on `xs` >> gvs[ao_post_flip_result_def, ao_post_flip_inst_shape]
QED

Triviality ao_live_peephole_support:
  wf_ssa fn /\ MEM i (fn_insts fn) ==>
  set (inst_uses
    (ao_resolve_iszero_inst (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) i))
    SUBSET set (fn_ir_vars fn)
Proof
  strip_tac >>
  `!j. MEM j (fn_insts fn) ==> set (inst_ir_vars j) SUBSET set (fn_ir_vars fn)` by
    (simp[inst_ir_vars_def, SUBSET_DEF] >>
     metis_tac[fn_insts_mem_block, fn_ir_vars_member]) >>
  irule ao_resolve_iszero_inst_support >> reverse conj_tac
  >- (fs[inst_ir_vars_def, SUBSET_DEF] >> metis_tac[]) >>
  rpt strip_tac >>
  rename1 `ALOOKUP (ao_live_targets dfg (ao_compute_fn_iszero_targets fn)) v = SOME ops` >>
  `ALOOKUP (ao_compute_fn_iszero_targets fn) v = SOME ops` by
    (irule alookup_filter_distinct >> fs[ao_live_targets_def] >>
     metis_tac[ao_compute_fn_iszero_targets_distinct,wf_ssa_def]) >>
  mp_tac (Q.INST [`insts` |-> `fn_insts fn`, `V` |-> `set (fn_ir_vars fn)`]
    algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_support) >>
  simp[GSYM ao_compute_fn_iszero_targets_def, EVERY_MEM] >> metis_tac[]
QED

Theorem ao_peephole_step:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  s0.vs_inst_idx = 0 /\ s0.vs_prev_bb = NONE /\
  (!i x. MEM i (fn_insts f0) /\ MEM x i.inst_outputs ==>
     lookup_var x s0 = NONE) /\
  ao_ranges_sound ctx f0 s0 ra /\
  ao_source_prefix ctx f0 s0 n k F s /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME i /\
  MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] /\
  live = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) /\
  ao_opt_producer dfg (ao_resolve_iszero_inst live i) = NONE /\
  out = ao_transform_inst dfg ra s.vs_current_bb s.vs_inst_idx live fr i /\
  fr "xor" = fr "not" /\ SND (fr "not") <> SND (fr "iz") /\
  ~MEM (SND (fr "not")) (fn_ir_vars f0) /\
  ~MEM (SND (fr "iz")) (fn_ir_vars f0) /\
  ao_same_frame s t /\
  (!u x. MEM u out /\ MEM (Var x) u.inst_operands /\ MEM x (fn_ir_vars f0) ==>
     lookup_var x s = lookup_var x t) /\
  (!e. step_inst k ctx i s <> Error e) ==>
  lift_result
    (\s' t'. ao_same_frame s' t' /\
       !x. MEM x i.inst_outputs ==>
         ao_main_lookup (~(i.inst_opcode = OR /\ ao_all_truthy dfg i))
           (lookup_var x s') (lookup_var x t'))
    (execution_equiv UNIV) (execution_equiv UNIV)
    (step_inst k ctx i s) (ao_cmp_exec_chunk k ctx out t)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  qabbrev_tac `p0 = ao_resolve_iszero_inst live i` >>
  qabbrev_tac `p = ao_pre_flip_inst p0` >>
  `MEM bb f0.fn_blocks /\ MEM i bb.bb_instructions` by
    (fs[get_instruction_def] >> metis_tac[lookup_block_MEM, EL_MEM]) >>
  `MEM i (fn_insts f0)` by metis_tac[fn_insts_def, mem_fn_insts_blocks] >>
  `p.inst_outputs = i.inst_outputs /\ p0.inst_outputs = i.inst_outputs /\
   p0.inst_opcode = i.inst_opcode` by
    simp[Abbr`p`, Abbr`p0`, ao_pre_flip_inst_shape, ao_resolve_iszero_inst_fields] >>
  `~is_comparator i.inst_opcode` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[passSharedDefsTheory.is_comparator_def] >> strip_tac >> gvs[]) >>
  `p.inst_opcode = i.inst_opcode` by
    (simp[Abbr`p`] >> metis_tac[ao_pre_flip_inst_shape]) >>
  `i.inst_opcode <> INVOKE /\ p0.inst_opcode <> INVOKE` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >> gvs[]) >>
  `?f. step_inst k ctx i s = exec_pure2 f i s` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     simp[step_inst_non_invoke, step_inst_base_opcode_eqs] >> metis_tac[]) >>
  `?x v. i.inst_outputs = [x] /\ step_inst k ctx i s = OK (update_var x v s)` by
    (qpat_x_assum `!e. step_inst k ctx i s <> Error e` mp_tac >>
     simp[exec_pure2_def] >> rpt CASE_TAC >> gvs[] >> metis_tac[]) >>
  rename1 `step_inst k ctx i s = OK (update_var x v s)` >>
  qpat_x_assum `step_inst k ctx i s = exec_pure2 _ i s` kall_tac >>
  qabbrev_tac `s1 = update_var x v s` >>
  `ao_same_frame s s` by simp[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
  `?u0. step_inst k ctx p0 s = OK u0 /\
        lookup_var x s1 = lookup_var x u0` by
    (Cases_on `step_inst k ctx p0 s` >>
     mp_tac (Q.INST [`t` |-> `s`, `inst` |-> `p0`, `dfg` |-> `dfg0`]
       ao_resolve_inst_step) >>
     gvs[Abbr`p0`, lift_result_def] >> metis_tac[]) >>
  rename1 `step_inst k ctx p0 s = OK u0` >>
  `step_inst_base p s = OK s1` by
    (simp[Abbr`p`] >> irule algebraicOptComposeProofsTheory.ao_pre_flip_base_ok >>
     `step_inst_base p0 s = OK u0` by metis_tac[step_inst_non_invoke] >>
     mp_tac (Q.SPECL [`p0`,`s`,`u0`,`s`]
       algebraicOptComposeProofsTheory.ao_scalar_exact_input_transport) >>
     fs[Abbr`s1`, lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
     strip_tac >> gvs[lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  `set (inst_uses p0) SUBSET set (fn_ir_vars f0)` by
    (simp[Abbr`p0`] >> metis_tac[ao_live_peephole_support]) >>
  `MEM x (fn_ir_vars f0)` by
    (simp[fn_ir_vars_member] >> qexistsl_tac [`bb`,`i`] >> simp[]) >>
  `!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
       ~MEM (Var y) p.inst_operands /\ ~MEM y p.inst_outputs` by
    (simp[Abbr`p`, algebraicOptMainRangeProofsTheory.ao_pre_flip_operand_mem] >>
     fs[SUBSET_DEF, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
  `!a w. MEM a p.inst_operands /\ eval_operand a s = SOME w ==>
       in_range (range_get_range ra s.vs_current_bb s.vs_inst_idx a) w` by
    metis_tac[] >>
  qabbrev_tac `xs = ao_peephole_inst dfg ra s.vs_current_bb s.vs_inst_idx fr p` >>
  `out = ao_post_flip_result xs` by
    (qpat_x_assum `out = ao_transform_inst _ _ _ _ _ _ _` SUBST1_TAC >>
     qpat_x_assum `Abbrev (p0 = _)`
       (fn th => simp[Abbr`xs`, Abbr`p`, ao_transform_inst_def,
                     GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >> gvs[]) >>
  `?w u. ao_cmp_exec_chunk k ctx xs s = OK u /\
        (u with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|>) = s /\
        lookup_var x u = SOME w /\
        (w = v \/ (i.inst_opcode = OR /\ ao_all_truthy dfg i /\ w = 1w /\ v <> 0w))` by
    (mp_tac (Q.SPECL [`p`,`s`,`x`,`v`,`dfg`,`ra`,`s.vs_current_bb`,
       `s.vs_inst_idx`,`fr`,`k`,`ctx`]
       algebraicOptComposeProofsTheory.ao_peephole_scalar_write_chunk) >>
     fs[Abbr`xs`, ao_all_truthy_def, lookup_var_def, update_var_def,
        finite_mapTheory.FLOOKUP_UPDATE] >>
     metis_tac[]) >>
  rename1 `ao_cmp_exec_chunk k ctx xs s = OK u` >>
  `ao_cmp_exec_chunk k ctx out s = OK u` by
    metis_tac[algebraicOptComposeProofsTheory.ao_post_flip_result_chunk_ok] >>
  `EVERY (\i. is_effect_free_op i.inst_opcode /\ ~is_terminator i.inst_opcode /\
      i.inst_opcode <> INVOKE /\ i.inst_opcode <> NOP /\ i.inst_opcode <> PHI) out /\
   EXISTS (\i. MEM x i.inst_outputs) out` by
    (simp[ao_peephole_post_flip, Abbr`xs`] >> irule ao_peephole_emits_scalar >> fs[]) >>
  qabbrev_tac `D = {x | lookup_var x s <> lookup_var x t}` >>
  `!j x. j < LENGTH out /\ x IN D /\ MEM (Var x) (EL j out).inst_operands ==>
       ?h. h < j /\ MEM x (EL h out).inst_outputs` by
    (rpt strip_tac >>
     rename1 `MEM (Var y) (EL j out).inst_operands` >>
     `MEM (EL j out) out` by simp[EL_MEM] >>
     `~MEM y (fn_ir_vars f0)` by
       (fs[Abbr`D`] >> metis_tac[]) >>
     `~MEM (Var y) p0.inst_operands` by
       (fs[SUBSET_DEF, inst_uses_def, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
     qpat_x_assum `out = ao_post_flip_result xs` kall_tac >>
     mp_tac (Q.INST [`inst` |-> `i`, `targets` |-> `live`, `lbl` |-> `s.vs_current_bb`,
        `idx` |-> `s.vs_inst_idx`, `v` |-> `y`]
        algebraicOptChunkDominanceTheory.ao_transform_inst_chunk_use) >>
     qpat_x_assum `out = ao_transform_inst _ _ _ _ _ _ _` (fn out_eq =>
       qpat_x_assum `Abbrev (p0 = _)` (fn resolve_eq =>
         simp[GSYM out_eq, GSYM (REWRITE_RULE [markerTheory.Abbrev_def] resolve_eq)]))) >>
  `!y. y NOTIN D ==> lookup_var y s = lookup_var y t` by simp[Abbr`D`] >>
  drule_all_then strip_assume_tac ao_peephole_replay_chunk >>
  rename1 `ao_cmp_exec_chunk k ctx out t = OK t1` >>
  `lookup_var x u = lookup_var x t1` by metis_tac[] >>
  qpat_x_assum `lookup_var x s1 = lookup_var x u0` kall_tac >>
  `lookup_var x s1 = SOME v` by
    simp[Abbr`s1`, lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  `ao_same_frame s1 t1` by
    (simp[Abbr`s1`] >>
     qpat_x_assum `u with <|vs_vars := s.vs_vars; vs_inst_idx := s.vs_inst_idx|> = s`
       (SUBST1_TAC o SYM) >>
     qpat_x_assum `ao_same_frame u t1` mp_tac >>
     simp[ao_same_frame_def, state_equiv_def, execution_equiv_def, update_var_def]) >>
  fs[lift_result_def, ao_main_lookup_def] >> metis_tac[]
QED

Theorem ao_live_resolve_signextend_literals:
  live = ao_live_targets dfg0 targets ==>
  (!v. ?z. ao_resolve_iszero_op live SIGNEXTEND (Var v) = Var z) /\
  (!op w. ao_resolve_iszero_op live SIGNEXTEND op = Lit w ==> op = Lit w)
Proof
  strip_tac >> qpat_x_assum `live = _` SUBST_ALL_TAC >>
  qabbrev_tac `live = ao_live_targets dfg0 targets` >>
  `!v. ?z. ao_resolve_iszero_op live SIGNEXTEND (Var v) = Var z` by
    (gen_tac >> simp[ao_resolve_iszero_op_def] >>
     Cases_on `ALOOKUP live v` >> simp[] >>
     rename1 `ALOOKUP live v = SOME (chn:operand list)` >>
     IF_CASES_TAC >> simp[] >>
     qpat_x_assum `ALOOKUP live v = _` (mp_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
     simp[Abbr`live`, ao_live_targets_def, MEM_FILTER] >> strip_tac >>
     qabbrev_tac `pos = 2 - (LENGTH chn - 1) MOD 2` >>
     `(LENGTH chn - 1) MOD 2 < 2` by simp[] >>
     `0 < pos /\ pos < LENGTH chn` by (unabbrev_all_tac >> decide_tac) >>
     Cases_on `chn` >> Cases_on `pos` >> fs[EVERY_EL] >>
     rename1 `?z. EL n ops = Var z` >>
     qpat_x_assum `!k. k < LENGTH ops ==> _` (qspec_then `n` mp_tac) >>
     simp[] >> Cases_on `EL n ops` >> simp[]) >>
  `!op w. ao_resolve_iszero_op live SIGNEXTEND op = Lit w ==> op = Lit w` by
    (Cases >> rpt gen_tac >~ [`ao_resolve_iszero_op live SIGNEXTEND (Var v)`] >-
       (first_x_assum (qspec_then `v` strip_assume_tac) >> simp[]) >>
     simp[ao_resolve_iszero_op_def]) >>
  simp[]
QED

(* What a place asks about ADDRESS and SIGNEXTEND, of the transform's output at a
   scalar opcode.  live has only variables after a chain's root, so no operand
   turns into a literal. *)
Theorem ao_transform_inst_producer_rows:
  MEM inst.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] /\
  live = ao_live_targets dfg0 targets /\
  MEM j (ao_transform_inst dfg ra lbl idx live fr inst) ==>
  j.inst_opcode <> ADDRESS /\
  !w x. j.inst_opcode = SIGNEXTEND /\ j.inst_operands = [Lit w; x] ==>
        inst.inst_opcode = SIGNEXTEND /\ ?y. inst.inst_operands = [Lit w; y]
Proof
  strip_tac >>
  `!op. (op = ADDRESS \/ op = SIGNEXTEND) /\ inst.inst_opcode <> op ==> j.inst_opcode <> op` by
    (rpt strip_tac >>
     mp_tac (Q.INST [`excluded` |-> `op`, `i` |-> `inst`, `targets` |-> `live`] transform_inst_opcode_absence) >>
     simp[EVERY_MEM, EXISTS_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
  conj_tac >- (first_x_assum (qspec_then `ADDRESS` mp_tac) >> simp[] >> fs[]) >>
  rpt strip_tac >>
  `inst.inst_opcode = SIGNEXTEND` by (first_x_assum (qspec_then `SIGNEXTEND` mp_tac) >> simp[]) >>
  drule ao_live_resolve_signextend_literals >> strip_tac >>
  `j = ao_resolve_iszero_inst live inst` by metis_tac[ao_transform_inst_signextend_member] >>
  `LENGTH inst.inst_operands = LENGTH j.inst_operands` by metis_tac[ao_resolve_iszero_inst_fields] >>
  qpat_x_assum `j = _` SUBST_ALL_TAC >>
  `?a b. inst.inst_operands = [a;b]` by fs[ao_resolve_iszero_inst_def, LENGTH_EQ_NUM_compute, MAP_EQ_CONS] >>
  `ao_resolve_iszero_op live SIGNEXTEND a = Lit w` by fs[ao_resolve_iszero_inst_def] >>
  metis_tac[]
QED

Triviality ao_peephole_scalar_wf:
  inst_wf p /\
  MEM p.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] ==>
  EVERY inst_wf (ao_peephole_inst dfg ra lbl idx fr p)
Proof
  strip_tac >>
  `?a b x. p.inst_operands = [a;b] /\ p.inst_outputs = [x]` by
    (qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  Cases_on `fr "not"` >> Cases_on `fr "xor"` >>
  qpat_x_assum `MEM p.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
  asm_simp_tac (srw_ss()) [ao_peephole_inst_def, LET_THM, ao_opt_shift_def,
     ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def, ao_opt_and_def,
     ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def] >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>>
  SPLIT_LT 4 (ALLGOALS (rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])), ALL_LT) >>
  rpt (CASE_TAC >> asm_simp_tac (srw_ss()) [inst_wf_def])
QED

(* That chunk is a place, the output truthy where the or is rewritten to
   one. *)
Theorem ao_peephole_place:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_ranges_sound ctx f0 s0 ra /\
  MEM bb f0.fn_blocks /\ get_instruction bb idx = SOME i /\
  ao_place_inv ctx f0 s0 truthy flipped
    ((bb.bb_label,idx,i.inst_id)::rest) g supply /\
  ao_alloc_fresh supply = (fr,supply') /\
  MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] /\
  live = ao_live_targets (dfg_build_function g)
           (ao_compute_fn_iszero_targets f0) /\
  inst = ao_resolve_iszero_inst live i /\
  dfg = dfg_build_function (ao_put i.inst_id [inst] g) /\
  ao_opt_producer dfg inst = NONE ==>
  ao_place ctx f0 s0
    (ao_value_rel
       (if i.inst_opcode = OR /\ ao_all_truthy dfg i
        then truthy UNION set i.inst_outputs else truthy) flipped)
    bb i (ao_transform_inst dfg ra bb.bb_label idx live fr i)
Proof
  strip_tac >>
  qabbrev_tac `out = ao_transform_inst dfg ra bb.bb_label idx live fr i` >>
  `MEM i bb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM i (fn_insts f0) /\ inst_wf i` by metis_tac[MEM_fn_insts, fn_inst_wf_def] >>
  `?j. FIND (\u. u.inst_id = i.inst_id) (fn_insts g) = SOME j` by
    (drule_all ao_place_inv_outputs >> strip_tac >>
     qpat_x_assum `MEM j (fn_insts g)` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
     simp[callLayoutDefsTheory.FIND_APPEND_CASE, FIND_thm] >>
     CASE_TAC >> simp[]) >>
  `~is_truthy_inst i.inst_opcode /\ ~is_terminator i.inst_opcode /\
    ~is_comparator i.inst_opcode /\ i.inst_opcode <> ASSIGN /\ i.inst_opcode <> PHI` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[is_comparator_def] >> strip_tac >> fs[is_truthy_inst_def, is_terminator_def]) >>
  `MEM i (fn_insts g)` by
    (drule_all ao_place_inv_slot >> strip_tac >>
     `bb' = bb` by
       (`lookup_block bb.bb_label f0.fn_blocks = SOME bb /\
         lookup_block bb.bb_label f0.fn_blocks = SOME bb'` suffices_by (strip_tac >> gvs[]) >>
        conj_tac >> irule MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
     `i' = i` by fs[] >>
     `j = i` by
       (qpat_x_assum `~is_truthy_inst i.inst_opcode` mp_tac >>
        fs[is_truthy_inst_def]) >>
     metis_tac[venomInstTheory.FIND_MEM]) >>
  `!u x. MEM u out /\ MEM (Var x) u.inst_operands /\ MEM x (fn_ir_vars f0) ==>
         x NOTIN truthy UNION flipped` by
    (mp_tac (Q.INST [`dfg0` |-> `dfg_build_function g`, `lbl` |-> `bb.bb_label`,
        `rest` |-> `(bb.bb_label,idx,i.inst_id)::rest`]
      ao_place_inv_exact_reads) >>
     asm_simp_tac bool_ss [Abbr `out`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `fr "xor" = fr "not" /\ SND (fr "not") <> SND (fr "iz") /\
    ~MEM (SND (fr "not")) (fn_ir_vars f0) /\ ~MEM (SND (fr "iz")) (fn_ir_vars f0)` by
    (mp_tac (Q.SPECL [`supply`, `set (fn_ir_vars f0)`, `fr`, `supply'`]
       algebraicOptMainLayoutProofsTheory.ao_alloc_fresh_scalar_separation) >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, SUBSET_DEF]) >>
  `ao_rewrite_layout i fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
  `EVERY (\u. ~is_terminator u.inst_opcode /\ u.inst_opcode <> PHI) out` by
    simp[Abbr `out`, ao_transform_inst_noncontrol] >>
  qabbrev_tac `p = ao_pre_flip_inst inst` >>
  `inst.inst_opcode = i.inst_opcode /\ inst.inst_outputs = i.inst_outputs /\
    LENGTH inst.inst_operands = LENGTH i.inst_operands` by
    (qpat_x_assum `inst = _` SUBST1_TAC >> simp[ao_resolve_iszero_inst_fields]) >>
  `p.inst_opcode = i.inst_opcode /\ p.inst_outputs = i.inst_outputs /\
    LENGTH p.inst_operands = LENGTH i.inst_operands` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
  `inst_wf p` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >> strip_tac >>
     fs[inst_wf_def]) >>
  `i.inst_outputs <> []` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[] >>
     rpt strip_tac >> fs[inst_wf_def]) >>
  `i.inst_opcode <> PARAM` by fs[MEM] >>
  `out = ao_post_flip_result (ao_peephole_inst dfg ra bb.bb_label idx fr p)` by
    (qunabbrev_tac `out` >> qunabbrev_tac `p` >>
     ONCE_REWRITE_TAC [ao_transform_inst_def] >> simp_tac bool_ss [LET_THM] >>
     ONCE_REWRITE_TAC [GSYM (ASSUME ``inst = ao_resolve_iszero_inst live i``)] >>
     asm_simp_tac (srw_ss()) []) >>
  `!u. inst_wf u ==> inst_wf (ao_post_flip_inst u)` by
    (gen_tac >> Cases_on `u.inst_operands` >> simp[ao_post_flip_inst_def] >>
     Cases_on `t` >> simp[ao_post_flip_inst_def] >>
     Cases_on `t'` >> simp[ao_post_flip_inst_def] >>
     IF_CASES_TAC >> simp[] >>
     qpat_x_assum `~is_lit_op _ /\ _` strip_assume_tac >>
     asm_simp_tac (srw_ss()) [inst_wf_def]) >>
  `EVERY inst_wf out` by
    (qpat_x_assum `out = ao_post_flip_result _` SUBST1_TAC >>
     `MEM p.inst_opcode [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
                          Div; SDIV; Mod; SMOD; OR; EQ]` by metis_tac[] >>
     drule_all ao_peephole_scalar_wf >>
     simp_tac (srw_ss()) [EVERY_MEM] >> strip_tac >>
     rpt strip_tac >> drule ao_post_flip_result_mem >> metis_tac[]) >>
  `!m. m < LENGTH out ==>
       if (EL m out).inst_opcode = PHI then phi_edge_uses_wf f0 bb (EL m out)
       else !v. MEM (Var v) (EL m out).inst_operands ==>
         def_available_at f0 bb (SOME i) v \/
         ?h. h < m /\ MEM v (EL h out).inst_outputs` by
    (mp_tac (Q.INST [`dfg0` |-> `dfg_build_function g`,
                     `lbl` |-> `bb.bb_label`, `chunk` |-> `out`]
       ao_transform_inst_available) >>
     asm_simp_tac bool_ss [Abbr `out`]) >>
  `!m x. m < LENGTH out /\ MEM (Var x) (EL m out).inst_operands ==>
       ~MEM x i.inst_outputs` by
    (rpt strip_tac >>
     `(EL m out).inst_opcode <> PHI` by
       (qpat_assum `EVERY (\u. _ /\ _) out`
          (mp_tac o Q.SPEC `EL m out` o SIMP_RULE (srw_ss()) [EVERY_MEM]) >>
        simp[EL_MEM]) >>
     qpat_assum `!m. m < LENGTH out ==> if _ then _ else _` (fn th =>
       let val at_m = MATCH_MP (Q.SPEC `m` th) (ASSUME ``m < LENGTH (out:instruction list)``)
           val reads = SIMP_RULE bool_ss [ASSUME ``(EL m out).inst_opcode <> PHI``] at_m
       in strip_assume_tac (MATCH_MP (Q.SPEC `x` reads)
            (ASSUME ``MEM (Var x) (EL m out).inst_operands``))
       end)
     >- metis_tac[algebraicOptFreshnessProofsTheory.ao_ssa_producer_operand_not_output] >>
     `MEM x (fn_ir_vars f0)` by (simp[fn_ir_vars_member] >> metis_tac[]) >>
     `x <> SND (fr "not") /\ x <> SND (fr "iz")` by
       metis_tac[ASSUME ``MEM x (fn_ir_vars f0)``] >>
     qpat_x_assum `out = ao_post_flip_result _` kall_tac >>
     qpat_x_assum `Abbrev (out = _)` kall_tac >>
     qpat_x_assum `ao_rewrite_layout _ _ _` mp_tac >>
     qpat_x_assum `MEM x (EL h out).inst_outputs` mp_tac >>
     qpat_x_assum `m < LENGTH out` mp_tac >>
     simp[ao_rewrite_layout_def, MAP_EQ_CONS, MAP_EQ_NIL, PULL_EXISTS] >>
     rpt strip_tac >>
     qpat_x_assum `out = _` SUBST_ALL_TAC >>
     qpat_x_assum `m < LENGTH _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
     rpt (qpat_x_assum `[SND (fr _)] = _.inst_outputs` (assume_tac o SYM)) >>
     `h = 0 \/ h = 1` by decide_tac >>
     qpat_x_assum `MEM x (EL h _).inst_outputs` mp_tac >>
     qpat_x_assum `h < m` mp_tac >> simp[] >> decide_tac) >>
  `!x. MEM x i.inst_outputs ==> x NOTIN flipped` by
    (rpt strip_tac >> qpat_x_assum `!x. x IN flipped ==> _` drule >> strip_tac >>
     `i' = i` by metis_tac[venomWfPropsTheory.ssa_outputs_same_inst, wf_ssa_def,
                             fn_insts_def] >> fs[]) >>
  `!j x. MEM j out /\ MEM x j.inst_outputs ==>
       MEM x i.inst_outputs \/ ~MEM x (fn_ir_vars f0)` by
    (drule algebraicOptShapeProofsTheory.ao_rewrite_layout_outputs >>
     simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
  `?j. MEM j out /\ j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs` by
    (qunabbrev_tac `out` >> irule ao_transform_inst_owner >> metis_tac[]) >>
  `!u. MEM u out ==> u.inst_opcode <> ADDRESS /\
       !w x. u.inst_opcode = SIGNEXTEND /\ u.inst_operands = [Lit w; x] ==>
         i.inst_opcode = SIGNEXTEND /\ ?y. i.inst_operands = [Lit w; y]` by
    (gen_tac >> strip_tac >>
     mp_tac (Q.INST [`inst` |-> `i`, `j` |-> `u`, `lbl` |-> `bb.bb_label`,
                     `dfg0` |-> `dfg_build_function g`,
                     `targets` |-> `ao_compute_fn_iszero_targets f0`] ao_transform_inst_producer_rows) >>
     asm_simp_tac bool_ss [Abbr `out`] >> strip_tac >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `out = ao_post_flip_result _` kall_tac >>
  simp_tac bool_ss [ao_place_def] >>
  `!u. MEM u out ==> ~is_terminator u.inst_opcode /\ u.inst_opcode <> PHI` by
    (qpat_assum `EVERY (\u. _ /\ _) out` (ACCEPT_TAC o SIMP_RULE (srw_ss()) [EVERY_MEM])) >>
  simp_tac (srw_ss()) [ASSUME ``i.inst_opcode <> PHI``,
                       ASSUME ``~is_terminator i.inst_opcode``] >>
  rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >~ [`EVERY (\j. j.inst_opcode <> PHI) out`] >-
    (simp[EVERY_MEM] >> metis_tac[])
  >~ [`EVERY (\j. ~is_terminator j.inst_opcode) out`] >-
    (simp[EVERY_MEM] >> metis_tac[])
  >- (qexists_tac `j'` >> simp[])
  >| [Q.X_GEN_TAC `u` >> strip_tac >>
      qpat_x_assum `!u. MEM u out ==> u.inst_opcode <> ADDRESS /\ _` (fn rows =>
        mp_tac (CONJUNCT1 (MATCH_MP (Q.SPEC `u` rows) (ASSUME ``MEM (u:instruction) out``)))) >>
      simp_tac bool_ss [ASSUME ``u.inst_opcode = ADDRESS``],
      rpt strip_tac >> qpat_assum `!u. MEM u out ==> u.inst_opcode <> ADDRESS /\ _` drule >> metis_tac[],
     rpt gen_tac >> strip_tac >>
      strip_tac >>
      `s.vs_current_bb = bb.bb_label` by metis_tac[lookup_block_label] >>
      `s.vs_inst_idx = idx` by
        (irule algebraicOptFreshnessProofsTheory.ao_wf_instruction_index >>
         qexistsl_tac [`bb`, `f0`] >> fs[get_instruction_def, AllCaseEqs()]) >>
      `!u x. MEM u out /\ MEM (Var x) u.inst_operands /\
             MEM x (fn_ir_vars f0) ==> lookup_var x s = lookup_var x t` by
        (rpt strip_tac >>
         `~MEM x i.inst_outputs` by metis_tac[MEM_EL] >>
         `x NOTIN truthy /\ x NOTIN flipped` by metis_tac[IN_UNION] >>
         qpat_x_assum `!j x. MEM j out /\ _ ==> ao_value_rel _ _ _ _ _` drule_all >>
         asm_simp_tac (srw_ss()) [ao_value_rel_def, ao_main_lookup_def, IN_UNION,
                                   COND_RAND]) >>
      mp_tac (Q.INST [`out` |-> `out`, `dfg0` |-> `dfg_build_function g`]
        ao_peephole_step) >>
      PURE_REWRITE_TAC [ASSUME ``s.vs_current_bb = bb.bb_label``,
                        ASSUME ``s.vs_inst_idx = idx``,
                        GSYM (ASSUME ``inst = ao_resolve_iszero_inst live i``)] >>
      impl_tac
      >- (rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> fs[Abbr `out`]) >>
      strip_tac >> irule passSimulationPropsTheory.lift_result_mono >>
      goal_assum (drule_at Any) >>
      simp[ao_value_rel_def, IN_UNION, COND_RAND] >>
      rpt strip_tac >>
      qpat_x_assum `!x. MEM x i.inst_outputs ==> ao_main_lookup _ _ _` drule >>
      Cases_on `x IN truthy` >> simp[] >>
      Cases_on `lookup_var x s1` >> Cases_on `lookup_var x s2` >>
      simp[ao_main_lookup_def] >> metis_tac[]]
QED

(* The same at a comparator, its output exact.  dfg0 and dfg are any. *)
Theorem ao_comparator_place:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_ranges_sound ctx f0 s0 ra /\
  MEM bb f0.fn_blocks /\ get_instruction bb idx = SOME i /\
  ao_place_inv ctx f0 s0 truthy flipped
    ((bb.bb_label,idx,i.inst_id)::rest) g supply /\
  ao_alloc_fresh supply = (fr,supply') /\
  is_comparator i.inst_opcode /\
  live = ao_live_targets dfg0 (ao_compute_fn_iszero_targets f0) ==>
  ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i
    (ao_transform_inst dfg ra bb.bb_label idx live fr i)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `MEM i bb.bb_instructions` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM i (fn_insts f0)` by metis_tac[MEM_fn_insts] >>
  `inst_wf i` by metis_tac[fn_inst_wf_def] >>
  `i.inst_opcode <> PHI /\ i.inst_opcode <> INVOKE /\ i.inst_opcode <> ASSIGN /\
    ~is_truthy_inst i.inst_opcode /\ ~is_terminator i.inst_opcode` by
    fs[is_comparator_def, is_truthy_inst_def, is_terminator_def] >>
  drule_all ao_place_inv_outputs >> strip_tac >>
  `FIND (\j. j.inst_id = i.inst_id) (fn_insts g) = SOME j` by
    (Cases_on `FIND (\j. j.inst_id = i.inst_id) (fn_insts g)`
     >- (gvs[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM, combinTheory.o_DEF] >> metis_tac[]) >>
     drule venomInstTheory.FIND_MEM >> strip_tac >> drule FIND_P >> strip_tac >>
     metis_tac[fn_insts_id_unique, ao_place_inv_def]) >>
  drule_all ao_place_inv_slot >> strip_tac >>
  `lookup_block bb.bb_label f0.fn_blocks = SOME bb /\
    lookup_block bb.bb_label f0.fn_blocks = SOME bb'` by
    (conj_tac >> irule venomExecProofsTheory.MEM_lookup_block >> fs[wf_function_def, fn_labels_def]) >>
  `bb' = bb` by gvs[] >>
  `j = i` by (gvs[] >> fs[is_comparator_def]) >>
  `MEM i (fn_insts g)` by metis_tac[] >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >> strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def,ao_fold_shape_def]) >>
  qabbrev_tac `out = ao_transform_inst dfg ra bb.bb_label idx live fr i` >>
  qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
  qabbrev_tac `p = ao_pre_flip_inst r` >>
  `r.inst_opcode = i.inst_opcode /\ r.inst_outputs = i.inst_outputs /\
    p.inst_outputs = i.inst_outputs /\ is_comparator p.inst_opcode` by
    simp[Abbr `r`, Abbr `p`, ao_resolve_iszero_inst_fields, ao_pre_flip_inst_shape] >>
  `!v. MEM (Var v) i.inst_operands ==> def_available_at f0 bb (SOME i) v` by
    (qpat_assum `wf_ssa f0` (mp_tac o CONJUNCT2 o REWRITE_RULE [wf_ssa_def]) >>
     simp[def_dominates_uses_def] >> disch_then (qspecl_then [`bb`,`i`] mp_tac) >>
     asm_simp_tac bool_ss []) >>
  `!a x. MEM a i.inst_operands /\ ao_resolve_iszero_op live i.inst_opcode a = Var x ==>
    def_available_at f0 bb (SOME i) x` by
    (rpt strip_tac >> irule ao_live_resolved_available >> asm_simp_tac bool_ss [] >>
     qexistsl_tac [`dfg0`,`a`,`i.inst_opcode`] >>
     qpat_assum `live = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  `!x. MEM (Var x) r.inst_operands ==>
    def_available_at f0 bb (SOME i) x /\ MEM x (fn_ir_vars f0) /\ ~MEM x i.inst_outputs` by
    (simp[Abbr `r`,ao_resolve_iszero_inst_def,MEM_MAP] >> rpt strip_tac >>
     `def_available_at f0 bb (SOME i) x` by
       (first_x_assum irule >> qexists_tac `y` >> asm_simp_tac bool_ss []) >>
     asm_simp_tac bool_ss []
     >- (qpat_assum `def_available_at _ _ _ _` (strip_assume_tac o REWRITE_RULE [def_available_at_def]) >>
         simp[fn_ir_vars_member] >> metis_tac[MEM_fn_insts]) >>
     mp_tac (Q.SPECL [`f0`,`bb`,`idx`,`i`,`x`]
       algebraicOptFreshnessProofsTheory.ao_ssa_producer_operand_not_output) >>
     asm_simp_tac bool_ss []) >>
  `!u x. MEM u out /\ MEM (Var x) u.inst_operands /\ MEM x (fn_ir_vars f0) ==>
    x NOTIN truthy UNION flipped` by
    (mp_tac (Q.INST [`rest` |-> `(bb.bb_label,idx,i.inst_id)::rest`,
       `out` |-> `out`, `lbl` |-> `bb.bb_label`] ao_place_inv_exact_reads) >>
     impl_tac >- asm_simp_tac bool_ss [Abbr `out`] >>
     disch_then (ACCEPT_TAC o CONJUNCT2)) >>
  qabbrev_tac `xs = ao_opt_comparator dfg ra bb.bb_label idx fr p` >>
  `?x. i.inst_outputs = [x]` by
    (qpat_assum `is_comparator i.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
     `LENGTH i.inst_outputs = 1` by
       (qpat_assum `inst_wf i` mp_tac >> qpat_assum `i.inst_opcode = _` mp_tac >>
        POP_ASSUM_LIST (K ALL_TAC) >> simp[inst_wf_def]) >>
     qpat_assum `LENGTH i.inst_outputs = 1` mp_tac >> simp[LENGTH_EQ_NUM_compute]) >>
  `out = ao_post_flip_result xs` by
    (simp[Abbr `out`, ao_transform_inst_def] >>
     qpat_assum `Abbrev (r = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (p = _)` (fn th => PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] th)]) >>
     qpat_assum `Abbrev (xs = _)` (fn th => PURE_REWRITE_TAC [REWRITE_RULE [markerTheory.Abbrev_def] th]) >>
     qpat_assum `i.inst_outputs = [x]` mp_tac >> qpat_assum `p.inst_outputs = _` mp_tac >>
     qpat_assum `r.inst_opcode = _` mp_tac >>
     qpat_assum `is_comparator i.inst_opcode` mp_tac >>
     qpat_assum `is_comparator p.inst_opcode` mp_tac >>
     POP_ASSUM_LIST (K ALL_TAC) >> simp[is_comparator_def] >> rpt strip_tac >>
     simp[ao_opt_producer_def, ao_peephole_inst_def]) >>
  `MEM x (fn_ir_vars f0) /\ x NOTIN flipped` by
    (conj_tac >- (simp[fn_ir_vars_member] >> qexistsl_tac [`bb`,`i`] >>
         qpat_assum `i.inst_outputs = [x]` (fn th => PURE_REWRITE_TAC [th]) >> simp[]) >>
     strip_tac >>
     Q.X_CHOOSE_THEN `owner:instruction` strip_assume_tac
       (MATCH_MP (ASSUME ``!z. z IN flipped ==>
          ?owner. MEM owner (fn_insts f0) /\ MEM z owner.inst_outputs /\
            ~MEM owner.inst_id (MAP (SND o SND) ((bb.bb_label,idx:num,i.inst_id)::rest))``)
        (ASSUME ``(x:string) IN flipped``)) >>
     `owner = i` by
       (`MEM x i.inst_outputs` by simp_tac (srw_ss()) [ASSUME ``i.inst_outputs = [x]``] >>
        qpat_assum `wf_ssa f0` (assume_tac o CONJUNCT1 o REWRITE_RULE [wf_ssa_def]) >>
        mp_tac (Q.SPECL [`f0`,`owner`,`i`,`x`] allocaRemapSSATheory.ssa_unique_output) >>
        asm_simp_tac bool_ss []) >>
     SUBST_ALL_TAC (ASSUME ``(owner:instruction) = i``) >>
     mp_tac (ASSUME ``~MEM i.inst_id (MAP (SND o SND) ((bb.bb_label,idx:num,i.inst_id)::rest))``) >>
     simp_tac (srw_ss()) [combinTheory.o_DEF]) >>
  `!y. y = SND (fr "not") \/ y = SND (fr "iz") ==> ~MEM y (fn_ir_vars f0)` by
    (mp_tac (ASSUME ``ir_supply_covers_fn supply f0``) >>
     simp_tac (srw_ss()) [ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[]) >>
  `!n k s t.
    lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\ ao_same_frame s t /\
    (!u y. MEM u out /\ MEM (Var y) u.inst_operands /\ MEM y (fn_ir_vars f0) ==>
      ao_value_rel truthy flipped y (lookup_var y s) (lookup_var y t)) /\
    ao_source_prefix ctx f0 s0 n k F s /\ get_instruction bb s.vs_inst_idx = SOME i /\
    (!e. step_inst k ctx i s <> Error e) ==>
    lift_result (\a b. ao_same_frame a b /\
      !y. MEM y i.inst_outputs ==> ao_value_rel truthy flipped y (lookup_var y a) (lookup_var y b))
      (execution_equiv UNIV) (execution_equiv UNIV)
      (step_inst k ctx i s) (ao_cmp_exec_chunk k ctx out t)` by
    (rpt gen_tac >> strip_tac >>
     qabbrev_tac `D = {y | MEM y (fn_ir_vars f0) /\ y <> x /\
        !u. MEM u out ==> ~MEM (Var y) u.inst_operands}` >>
     qabbrev_tac `u = t with vs_vars :=
       FUNION (DRESTRICT s.vs_vars D) (DRESTRICT t.vs_vars (COMPL D))` >>
     `!y. lookup_var y u = if y IN D then lookup_var y s else lookup_var y t` by
       (rw[Abbr `u`, lookup_var_def, finite_mapTheory.FLOOKUP_DRESTRICT,
           finite_mapTheory.FLOOKUP_FUNION] >> CASE_TAC >> simp[]) >>
     `ao_same_frame s u /\ state_equiv D u (t with vs_inst_idx := u.vs_inst_idx)` by
       fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, Abbr `u`] >>
     `!y. MEM (Var y) r.inst_operands ==> lookup_var y s = lookup_var y u` by
       (rpt strip_tac >> Cases_on `y IN D` >> simp[] >>
        fs[Abbr `D`, ao_value_rel_def, ao_main_lookup_def] >> metis_tac[]) >>
     `s.vs_inst_idx = idx /\ s.vs_current_bb = bb.bb_label` by
       (conj_tac >- (fs[get_instruction_def, AllCaseEqs()] >>
          `ALL_DISTINCT (MAP (\j. j.inst_id) bb.bb_instructions)` by
             metis_tac[fn_inst_ids_block_distinct, wf_function_def] >>
          metis_tac[ALL_DISTINCT_EL_IMP, EL_MAP, LENGTH_MAP]) >>
        metis_tac[lookup_block_label]) >>
     `?s1. step_inst k ctx i s = OK s1` by
       (qpat_assum `!e. step_inst k ctx i s <> Error e` mp_tac >>
        qpat_assum `is_comparator i.inst_opcode` mp_tac >> POP_ASSUM_LIST (K ALL_TAC) >>
        simp[is_comparator_def] >> strip_tac >>
        simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def] >>
        rpt CASE_TAC >> gvs[]) >>
     `?u1. step_inst_base p u = OK u1 /\ ao_same_frame s1 u1 /\
        lookup_var x s1 = lookup_var x u1` by
       (mp_tac (Q.INST [`dfg` |-> `dfg0`, `t` |-> `u`, `inst` |-> `r`] ao_resolve_inst_step) >>
        impl_tac >- (rpt conj_tac >>
          TRY (first_assum ACCEPT_TAC)
          >- (qpat_assum `live = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >> simp[Abbr `r`]) >>
          qpat_assum `~is_truthy_inst i.inst_opcode` (fn th => PURE_REWRITE_TAC [EQF_INTRO th]) >>
          simp_tac bool_ss [ao_main_lookup_def] >> first_assum ACCEPT_TAC) >>
        Cases_on `step_inst k ctx r u` >> simp_tac (srw_ss())
          [ASSUME ``step_inst k ctx i s = OK s1``, lift_result_def] >> strip_tac >>
        rename1 `step_inst k ctx r u = OK mid` >>
        qexists_tac `mid` >>
        `step_inst_base r u = OK mid` by metis_tac[step_inst_non_invoke] >>
        simp[Abbr `p`, algebraicOptComposeProofsTheory.ao_pre_flip_base_ok] >>
        qpat_assum `!y. MEM y i.inst_outputs ==> _` (qspec_then `x` mp_tac) >>
        simp_tac (srw_ss()) [ASSUME ``i.inst_outputs = [x]``]) >>
     `!a w. MEM a p.inst_operands /\ eval_operand a u = SOME w ==>
       in_range (range_get_range ra bb.bb_label idx a) w` by
       (rpt strip_tac >> `eval_operand a u = eval_operand a s` by
          (`MEM a r.inst_operands` by
             (mp_tac (ASSUME ``MEM a p.inst_operands``) >>
              simp_tac (srw_ss()) [algebraicOptMainRangeProofsTheory.ao_pre_flip_operand_mem,
                REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (p = ao_pre_flip_inst r)``)]) >>
           `u.vs_labels = s.vs_labels` by
             (mp_tac (AP_TERM ``venom_state_vs_labels`` (CONJUNCT2 (CONJUNCT1
               (REWRITE_RULE [ao_same_frame_def, state_equiv_def, execution_equiv_def]
                 (ASSUME ``ao_same_frame s u``))))) >> simp_tac (srw_ss()) [stateFrameTheory.execution_frame_def]) >>
           Cases_on `a` >> REWRITE_TAC [eval_operand_def] >> metis_tac[]) >>
        metis_tac[]) >>
     `!y. y = SND (fr "not") \/ y = SND (fr "iz") ==>
        ~MEM (Var y) p.inst_operands /\ ~MEM y p.inst_outputs` by
       (simp_tac (srw_ss()) [algebraicOptMainRangeProofsTheory.ao_pre_flip_operand_mem,
          REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (p = ao_pre_flip_inst r)``),
          REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def]
            (ASSUME ``Abbrev (p = ao_pre_flip_inst r)``)] (ASSUME ``p.inst_outputs = i.inst_outputs``)] >>
        metis_tac[MEM]) >>
     mp_tac (Q.SPECL [`dfg`,`ra`,`bb.bb_label`,`idx`,`fr`,`p`,`u`,`u1`,`k`,`ctx`]
       algebraicOptSequenceLocalProofsTheory.ao_opt_comparator_chunk_correct) >>
     impl_tac >- (assume_tac (REWRITE_RULE [is_comparator_def] (ASSUME ``is_comparator p.inst_opcode``)) >>
       rpt conj_tac >> first_assum ACCEPT_TAC) >>
     PURE_REWRITE_TAC [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
         (ASSUME ``Abbrev (xs = ao_opt_comparator dfg ra bb.bb_label idx fr p)``))] >>
     disch_then (Q.X_CHOOSE_THEN `aligned` strip_assume_tac) >>
     `ao_cmp_exec_chunk k ctx out u = OK aligned` by
       metis_tac[algebraicOptComposeProofsTheory.ao_post_flip_result_chunk_ok] >>
     mp_tac (Q.SPECL [`out`,`k`,`ctx`,`D`,`u`,`t`] ao_chunk_replay) >>
     impl_tac >- (conj_tac >- first_assum ACCEPT_TAC >> simp[Abbr `D`] >> metis_tac[]) >>
     Cases_on `ao_cmp_exec_chunk k ctx out t` >> simp_tac (srw_ss()) [lift_result_def,
       ASSUME ``ao_cmp_exec_chunk k ctx out u = OK aligned``, ASSUME ``step_inst k ctx i s = OK s1``] >>
     strip_tac >> `x NOTIN D` by simp[Abbr `D`] >>
     `lookup_var x aligned = lookup_var x u1` by metis_tac[] >>
     rename1 `ao_cmp_exec_chunk k ctx out t = OK final_state` >>
     mp_tac (AP_TERM ``\q:venom_state. (execution_frame q,q.vs_current_bb,q.vs_prev_bb)``
       (ASSUME ``(aligned with <|vs_vars := u1.vs_vars; vs_inst_idx := u1.vs_inst_idx|>) = u1``)) >>
     mp_tac (ASSUME ``state_equiv D aligned (final_state with vs_inst_idx := aligned.vs_inst_idx)``) >>
     mp_tac (ASSUME ``ao_same_frame s1 u1``) >>
     simp_tac bool_ss [ao_same_frame_def, state_equiv_def, execution_equiv_def, MEM,
       stateFrameTheory.execution_frame_updates, venom_state_accfupds, pairTheory.PAIR_EQ, IN_UNIV,
       lookup_var_def, ao_value_rel_def, EQF_INTRO (ASSUME ``(x:string) NOTIN flipped``),
       ASSUME ``i.inst_outputs = [x]``, combinTheory.K_THM, BETA_THM] >>
     metis_tac[REWRITE_RULE [lookup_var_def] ao_main_lookup_refl,
       REWRITE_RULE [lookup_var_def] (ASSUME ``lookup_var x aligned = lookup_var x u1``),
       REWRITE_RULE [lookup_var_def] (ASSUME ``lookup_var x s1 = lookup_var x u1``)]) >>
  `EVERY (\j. ~is_terminator j.inst_opcode /\ j.inst_opcode <> PHI) out` by
    (simp[Abbr `out`] >> metis_tac[ao_transform_inst_noncontrol]) >>
  simp_tac bool_ss [Once ao_place_def] >> rpt conj_tac
  >~ [`EVERY (\j. j.inst_opcode = PHI <=> _) _`] >-
    (qpat_assum `EVERY _ out` mp_tac >> simp_tac bool_ss [EVERY_MEM, EQF_INTRO (ASSUME ``~(i.inst_opcode = PHI)``)] >> metis_tac[])
  >~ [`i.inst_opcode = PHI ==> _`] >- simp[]
  >~ [`EVERY (\j. is_terminator j.inst_opcode <=> _) _`] >-
    (qpat_assum `EVERY _ out` mp_tac >> simp_tac bool_ss [EVERY_MEM, EQF_INTRO (ASSUME ``~(is_terminator i.inst_opcode)``)] >> metis_tac[])
  >~ [`is_terminator i.inst_opcode ==> _`] >- simp[]
  >~ [`?j. MEM j out /\ j.inst_id = i.inst_id /\ j.inst_outputs = i.inst_outputs`] >-
    (simp_tac bool_ss [Abbr `out`] >> irule ao_transform_inst_owner >>
     qexistsl_tac [`supply`, `supply'`] >> first_assum ACCEPT_TAC)
  >~ [`(EL _ out).inst_opcode = PHI`] >-
    (mp_tac (Q.INST [`f0` |-> `f0`, `bb` |-> `bb`, `idx` |-> `idx`, `i` |-> `i`,
       `live` |-> `live`, `dfg0` |-> `dfg0`, `dfg` |-> `dfg`, `ra` |-> `ra`,
       `lbl` |-> `bb.bb_label`, `fr` |-> `fr`, `chunk` |-> `out`] ao_transform_inst_available) >>
     asm_simp_tac bool_ss [Abbr `out`])
  >~ [`_ \/ ~MEM _ (fn_ir_vars f0)`] >-
    (`ao_rewrite_layout i fr out` by simp[Abbr `out`, ao_transform_inst_layout] >>
     drule ao_rewrite_layout_outputs >>
     qpat_assum `ir_supply_covers_fn supply f0` mp_tac >>
     qpat_assum `~MEM (SND (fr "iz")) _` mp_tac >> qpat_assum `~MEM (SND (fr "not")) _` mp_tac >>
     rpt (pop_assum kall_tac) >> simp[SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS,
       ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >> metis_tac[])
  >~ [`_.inst_opcode = ADDRESS`] >-
    (`EVERY (\j. j.inst_opcode <> ADDRESS) out` suffices_by (simp[EVERY_MEM] >> metis_tac[]) >> simp_tac bool_ss [Abbr `out`] >> irule transform_inst_opcode_absence >> qpat_assum `is_comparator i.inst_opcode` mp_tac >> rpt (pop_assum kall_tac) >> rw[is_comparator_def] >> fs[])
  >~ [`_.inst_opcode = SIGNEXTEND`] >-
    (`EVERY (\j. j.inst_opcode <> SIGNEXTEND) out` suffices_by (simp[EVERY_MEM] >> metis_tac[]) >> simp_tac bool_ss [Abbr `out`] >> irule transform_inst_opcode_absence >> qpat_assum `is_comparator i.inst_opcode` mp_tac >> rpt (pop_assum kall_tac) >> rw[is_comparator_def] >> fs[])
  >~ [`EVERY inst_wf out`] >-
    (simp_tac bool_ss [Abbr `out`] >> irule ao_transform_inst_comparator_wf >>
     asm_simp_tac bool_ss []) >>
  rpt gen_tac >> strip_tac >> conj_tac
  >- (strip_tac >> first_x_assum irule >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
  simp[]
QED

(* ===== The visits ===== *)

(* The function a visit reads its uses and producers from: g with the visited
   instruction resolved.  It is the visit's result, but for the supply, where
   no rule rewrites the instruction. *)
Theorem ao_resolve_step:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME i /\
  inst = ao_resolve_iszero_inst
           (ao_live_targets (dfg_build_function g)
              (ao_compute_fn_iszero_targets f0)) i ==>
  ?truthy'.
    truthy SUBSET truthy' /\
    ao_place_inv ctx f0 s0 truthy' flipped rest
      (ao_put i.inst_id [inst] g) supply
Proof
  strip_tac >> drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM p (ao_places f0)` by metis_tac[MEM_APPEND, MEM] >>
  `?bb src. MEM bb f0.fn_blocks /\ MEM src bb.bb_instructions /\ src.inst_id = i.inst_id` by
    (PairCases_on `p` >> fs[] >> drule ao_places_member >> strip_tac >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM src.inst_id (MAP (SND o SND) (p::rest))` by simp[] >>
  `?chunk. ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb src chunk /\
           ao_waiting f0 (truthy UNION flipped) src chunk /\ MEM i chunk /\
           (!u. MEM u chunk ==> MEM u (fn_insts g))` by
    (drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     rename1 `ao_place _ _ _ _ _ _ parts` >>
     qpat_assum `ao_place _ _ _ _ _ _ _`
       (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
     `!u. MEM u parts ==> MEM u (fn_insts g)` by metis_tac[MEM_FLAT, MEM_fn_insts] >>
     `j = i` by metis_tac[fn_insts_id_unique] >> metis_tac[]) >>
  Cases_on `inst = i` >- suspend "unchanged" >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  `!v chn. ALOOKUP live v = SOME chn ==>
     ALOOKUP (ao_compute_iszero_targets (fn_insts f0)) v = SOME chn` by
    (rpt strip_tac >> simp_tac bool_ss [GSYM ao_compute_fn_iszero_targets_def] >>
     irule alookup_filter_distinct >> conj_tac
     >- fs[wf_ssa_def, ao_compute_fn_iszero_targets_distinct] >>
     qpat_x_assum `ALOOKUP live _ = SOME _` mp_tac >>
     simp_tac bool_ss [Abbr `live`, ao_live_targets_def] >> strip_tac >>
     goal_assum (drule_at Any)) >>
  `!v chn. ALOOKUP live v = SOME chn ==>
     ?prod. MEM prod (fn_insts f0) /\ prod.inst_opcode = ISZERO /\ prod.inst_outputs = [v]` by
    (rpt strip_tac >>
     `ALOOKUP (ao_compute_iszero_targets (fn_insts f0)) v = SOME chn` by metis_tac[] >>
     `chn <> [] /\ 1 < LENGTH chn /\ LAST chn = Var v` by
       metis_tac[ao_compute_iszero_targets_min_length, ao_compute_iszero_targets_witnesses] >>
     `SUC (LENGTH chn - 2) = PRE (LENGTH chn) /\ SUC (LENGTH chn - 2) < LENGTH chn` by decide_tac >>
     `EL (SUC (LENGTH chn - 2)) chn = Var v` by metis_tac[LAST_EL] >>
     drule ao_compute_iszero_targets_adjacent >>
     disch_then (qspec_then `LENGTH chn - 2` mp_tac) >> asm_simp_tac bool_ss [] >> strip_tac >> qexists_tac `prod` >> fs[]) >>
  qpat_assum `ao_waiting f0 _ src chunk` mp_tac >>
  simp_tac bool_ss [ao_waiting_def] >>
  disch_then (strip_assume_tac o REWRITE_RULE [DISJ_ASSOC])
  >~ [`chunk = [iz; src with inst_operands := [Var t]]`] >- suspend "two"
  >~ [`chunk = [src with inst_opcode := ASSIGN]`] >- suspend "copy" >>
  suspend "singleton"
QED
Resume ao_resolve_step[unchanged]:
  `!xs. (!u. MEM u xs /\ u.inst_id = i.inst_id ==> u = i) ==>
        FLAT (MAP (\u. if u.inst_id = i.inst_id then [i] else [u]) xs) = xs` by
    (Induct >> simp[] >> rpt strip_tac >> IF_CASES_TAC >> simp[] >> metis_tac[]) >>
  `ao_put i.inst_id [inst] g = g` by
    (qpat_assum `inst = i` (fn th => REWRITE_TAC [th, ao_put_def]) >>
     simp_tac (srw_ss()) [ir_function_component_equality] >>
     CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >>
     simp_tac (srw_ss()) [MAP_EQ_f, basic_block_component_equality] >> rpt strip_tac >> first_x_assum irule >>
     metis_tac[MEM_fn_insts, fn_insts_id_unique]) >>
  qpat_assum `ao_put _ _ _ = g` SUBST1_TAC >>
  qexists_tac `truthy` >> asm_simp_tac bool_ss [SUBSET_REFL, ao_place_inv_def, ao_fold_shape_def] >> rpt conj_tac >> TRY (first_assum ACCEPT_TAC)
  >- (qexists_tac `visited ++ [p]` >> simp[GSYM APPEND_ASSOC])
  >- (rpt strip_tac >> qpat_assum `!x. x IN flipped ==> ?u. _` (qspec_then `x` mp_tac) >>
      impl_tac >- first_assum ACCEPT_TAC >>
      disch_then (qx_choose_then `prod` strip_assume_tac) >>
      qexists_tac `prod` >> fs[MAP, MEM]) >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> simp[] >> rpt strip_tac >> goal_assum (drule_at Any) >>
  simp[] >> irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> simp[]
QED
Resume ao_resolve_step[two]:
  `MEM (src with inst_operands := [Var t]) (fn_insts g)` by
    (qpat_x_assum `!u. MEM u chunk ==> _` irule >> simp[]) >>
  `i = src with inst_operands := [Var t]` by
    (irule fn_insts_id_unique >> simp[] >> qexists_tac `g` >> simp[]) >>
  `ALOOKUP live t = NONE` by
    (Cases_on `ALOOKUP live t` >> simp[] >>
     qpat_assum `!v chn. ALOOKUP live v = SOME chn ==> ?prod. _` drule >>
     strip_tac >> qpat_x_assum `MEM prod (fn_insts f0)`
       (qx_choose_then `producer_bb` strip_assume_tac o REWRITE_RULE [unitLabelMapIdentityTheory.fn_insts_MEM]) >>
     qpat_x_assum `~MEM t (fn_ir_vars f0)` mp_tac >> simp[fn_ir_vars_member] >>
     qexistsl_tac [`producer_bb`, `prod`] >> simp[]) >>
  `inst = i` by fs[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def, instruction_component_equality] >>
  fs[]
QED
Resume ao_resolve_step[copy]:
  `i = src with inst_opcode := ASSIGN` by fs[] >>
  `ALOOKUP live v = NONE` by
    (Cases_on `ALOOKUP live v` >> simp[] >>
     qpat_assum `!v chn. ALOOKUP live v = SOME chn ==> ?prod. _` drule >>
     strip_tac >>
     qpat_assum `!u. MEM u (fn_insts f0) /\ u.inst_opcode = ISZERO ==> _` drule_all >>
     strip_tac >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[MEM]) >>
  `inst = i` by fs[ao_resolve_iszero_inst_def, ao_resolve_iszero_op_def, instruction_component_equality] >>
  fs[]
QED
Resume ao_resolve_step[singleton]:
  `i = src` by fs[] >>
  qpat_x_assum `i = src` (SUBST_ALL_TAC o SYM) >>
  `inst.inst_opcode = i.inst_opcode /\ inst.inst_id = i.inst_id /\ inst.inst_outputs = i.inst_outputs /\
   inst.inst_operands = MAP (ao_resolve_iszero_op live i.inst_opcode) i.inst_operands` by
    fs[ao_resolve_iszero_inst_def] >>
  `i.inst_opcode <> ISZERO` by
    (strip_tac >> qpat_x_assum `inst <> i` mp_tac >>
     `ao_resolve_iszero_op live ISZERO = I` by
       simp[FUN_EQ_THM, algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self] >>
     simp[ao_resolve_iszero_inst_def, instruction_component_equality]) >>
  `!v chn op. ALOOKUP live v = SOME chn /\ MEM op chn ==> ~is_label_operand op` by
    metis_tac[algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_no_labels] >>
  `get_successors inst = get_successors i` by metis_tac[ao_resolve_iszero_inst_successors] >>
  `!v chn m. ALOOKUP live v = SOME chn /\ SUC m < LENGTH chn ==>
     ?prod x. MEM prod (fn_insts f0) /\ prod.inst_opcode = ISZERO /\
          prod.inst_operands = [EL m chn] /\ prod.inst_outputs = [x] /\ EL (SUC m) chn = Var x` by
    (rpt strip_tac >> qpat_assum `!v chn. ALOOKUP live v = SOME chn ==> ALOOKUP _ _ = _` drule >>
     strip_tac >> drule ao_compute_iszero_targets_adjacent >> disch_then (qspec_then `m` mp_tac) >> simp[]) >>
  `inst_wf i /\ inst_wf inst` by metis_tac[ao_live_resolved_wf, fn_inst_wf_def, MEM_fn_insts] >>
  `!x. MEM x i.inst_outputs ==> x NOTIN flipped` by
    (rpt strip_tac >> qpat_assum `!x. x IN flipped ==> ?u. _` drule >> strip_tac >>
     `i = i'` by (irule venomWfPropsTheory.ssa_outputs_same_inst >> simp[GSYM fn_insts_def] >>
       metis_tac[wf_ssa_def, MEM_fn_insts]) >> fs[]) >>
  `set (inst_uses inst) SUBSET set (fn_ir_vars f0)` by
    (qpat_assum `inst = _` (fn th => ONCE_REWRITE_TAC[th]) >>
     irule ao_resolve_iszero_inst_support >> conj_tac
     >- (rpt strip_tac >> irule algebraicOptMainShapeProofsTheory.ao_compute_iszero_targets_support >>
         rename1 `ALOOKUP live v = SOME chn` >> qexistsl_tac [`chn`, `fn_insts f0`, `v`] >>
         simp[EVERY_MEM, SUBSET_DEF, fn_ir_vars_member] >>
         metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM, inst_ir_vars_def, MEM_APPEND]) >>
     simp[SUBSET_DEF, fn_ir_vars_member] >> metis_tac[]) >>
  `!x. MEM (Var x) inst.inst_operands ==>
     x NOTIN flipped /\ (~is_truthy_inst i.inst_opcode ==> x NOTIN truthy)` by
    (suspend "reads") >>
  `ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i [inst]` by
    (simp_tac (srw_ss()) [ao_place_def, AllCaseEqs()] >>
     asm_simp_tac bool_ss [] >> rpt conj_tac
     >- suspend "available"
     >- suspend "signextend"
     >> suspend "runs") >>
  suspend "put"
QED
Resume ao_resolve_step[available]:
  qpat_assum `ao_place _ _ _ _ bb i _` (mp_tac o cj 8 o REWRITE_RULE [ao_place_def]) >>
  Cases_on `i.inst_opcode = PHI` >> simp[MEM_MAP] >> strip_tac
  >- (simp_tac bool_ss [Abbr `live`] >> irule ao_live_resolved_phi_edges >> simp[]) >>
  rpt strip_tac >> irule ao_live_resolved_available >> simp[] >>
  qexistsl_tac [`dfg_build_function g`, `y`, `i.inst_opcode`] >> fs[Abbr `live`] >> metis_tac[]
QED
Resume ao_resolve_step[signextend]:
  rpt strip_tac >>
  qpat_x_assum `MAP _ i.inst_operands = _` mp_tac >>
  simp_tac (srw_ss()) [MAP_EQ_CONS, MAP_EQ_NIL] >> strip_tac >>
  rename1 `Lit w = ao_resolve_iszero_op live _ op` >>
  `op = Lit w` suffices_by
    (strip_tac >> rename1 `i.inst_operands = op :: tail` >> rename1 `tail = [second]` >>
     qexists_tac `second` >> REWRITE_TAC [ASSUME ``i.inst_operands = op :: tail``,
       ASSUME ``(tail:operand list) = [second]``, ASSUME ``op = Lit w``]) >>
  qpat_x_assum `Lit w = ao_resolve_iszero_op live _ op` mp_tac >>
  Cases_on `op` >> simp[ao_resolve_iszero_op_def] >>
  rename1 `ALOOKUP live v` >> Cases_on `ALOOKUP live v` >> simp[] >>
  rename1 `ALOOKUP live v = SOME chn` >> IF_CASES_TAC >> simp[] >>
  qabbrev_tac `m = 2 - (LENGTH chn - 1) MOD 2` >>
  `(LENGTH chn - 1) MOD 2 < 2` by simp[] >>
  `SUC (PRE m) = m` by (unabbrev_all_tac >> decide_tac) >>
  `SUC (PRE m) < LENGTH chn` by (unabbrev_all_tac >> decide_tac) >>
  qpat_assum `!v chn m. ALOOKUP live v = SOME chn /\ _ ==> _`
    (qspecl_then [`v`, `chn`, `PRE m`] mp_tac) >>
  asm_simp_tac bool_ss [] >> strip_tac >> fs[]
QED
Resume ao_resolve_step[reads]:
  `!v chn m x. ALOOKUP live v = SOME chn /\ m < LENGTH chn /\ EL m chn = Var x ==>
     x NOTIN flipped /\ (m <> 0 ==> x NOTIN truthy)` by
    (rpt gen_tac >> strip_tac >> Cases_on `m` >> asm_simp_tac bool_ss [numTheory.NOT_SUC]
     >- suspend "root" >>
     qpat_assum `!v chn m. ALOOKUP live v = SOME chn /\ _ ==> _`
       (qspecl_then [`v`, `chn`, `n`] mp_tac) >>
     impl_tac >- asm_simp_tac bool_ss [] >>
     disch_then (qx_choose_then `prod` (qx_choose_then `z` strip_assume_tac)) >>
     qpat_assum `!u. MEM u (fn_insts f0) /\ u.inst_opcode = ISZERO ==> _` drule_all >>
     strip_tac >> fs[DISJOINT_DEF, EXTENSION] >> metis_tac[MEM]) >>
  `!v. MEM (Var v) i.inst_operands /\
       ao_resolve_iszero_op live i.inst_opcode (Var v) = Var v ==>
       ~is_truthy_inst i.inst_opcode /\ i.inst_opcode <> ASSIGN` by
    (rpt strip_tac >>
     `!x. MEM (Var x) i.inst_operands ==> x = v` by
       (qpat_x_assum `inst_wf i` mp_tac >> fs[is_truthy_inst_def] >>
        simp[inst_wf_def, LENGTH_EQ_NUM_compute] >> rpt strip_tac >> gvs[MEM]) >>
     `MAP (ao_resolve_iszero_op live i.inst_opcode) i.inst_operands = i.inst_operands` by
       (CONV_TAC (RAND_CONV (REWR_CONV (GSYM (CONJUNCT1 MAP_ID)))) >>
        simp_tac bool_ss [MAP_EQ_f, BETA_THM] >>
        Cases >- simp[ao_resolve_iszero_op_def] >~ [`Label _`] >- simp[ao_resolve_iszero_op_def] >>
        strip_tac >> rename1 `ao_resolve_iszero_op live _ (Var input) = Var input` >>
        qpat_assum `!x. MEM (Var x) i.inst_operands ==> _` (qspec_then `input` mp_tac) >>
        fs[]) >>
     qpat_x_assum `inst <> i` mp_tac >> asm_simp_tac (srw_ss()) [instruction_component_equality, ao_resolve_iszero_inst_def]) >>
  gen_tac >> qpat_assum `inst.inst_operands = _` (fn th => ONCE_REWRITE_TAC[th]) >>
  simp_tac (srw_ss()) [MEM_MAP] >> strip_tac >>
  `?v. MEM (Var v) i.inst_operands /\ ao_resolve_iszero_op live i.inst_opcode (Var v) = Var x` by
    (Cases_on `y` >> fs[ao_resolve_iszero_op_def] >> metis_tac[]) >>
  Cases_on `x = v`
  >- (qpat_x_assum `x = v` SUBST_ALL_TAC >>
      qpat_assum `!v. MEM (Var v) i.inst_operands /\ _ ==> _` (qspec_then `v` mp_tac) >>
      impl_tac >- asm_simp_tac bool_ss [] >>
      strip_tac >> metis_tac[IN_UNION]) >>
  `?chn m. ALOOKUP live v = SOME chn /\ m < LENGTH chn /\ EL m chn = Var x /\
          (m = 0 ==> is_truthy_inst i.inst_opcode)` by
    (qpat_x_assum `Var x = ao_resolve_iszero_op live _ y` kall_tac >>
     Cases_on `ALOOKUP live v` >- fs[ao_resolve_iszero_op_def] >>
     rename1 `ALOOKUP live v = SOME chn` >>
     qpat_x_assum `ao_resolve_iszero_op live _ (Var v) = Var x` mp_tac >>
     asm_simp_tac bool_ss [ao_resolve_iszero_op_def, operand_case_def, LET_THM, optionTheory.option_case_def] >>
     qabbrev_tac `m = if i.inst_opcode = JNZ \/ i.inst_opcode = ASSERT \/ i.inst_opcode = ASSERT_UNREACHABLE
                 then (LENGTH chn - 1) MOD 2 else 2 - (LENGTH chn - 1) MOD 2` >>
     Cases_on `m < LENGTH chn - 1 /\ m < LENGTH chn` >>
     asm_simp_tac (srw_ss()) [] >> strip_tac >> qexists_tac `m` >> asm_simp_tac bool_ss [] >>
     simp[Abbr `m`, is_truthy_inst_def] >> IF_CASES_TAC >> simp[] >>
     `(LENGTH chn - 1) MOD 2 < 2` by simp[] >> decide_tac) >>
  metis_tac[]

QED
Resume ao_resolve_step[root]:
  `1 < LENGTH chn` by metis_tac[ao_compute_iszero_targets_min_length] >>
  qpat_assum `!v chn m. ALOOKUP live v = SOME chn /\ _ ==> _`
    (qspecl_then [`v`, `chn`, `0`] mp_tac) >> simp[] >>
  disch_then (qx_choose_then `prod` (qx_choose_then `z` strip_assume_tac)) >>
  `MEM (Var z) (TL chn)` by (Cases_on `chn` >> fs[] >> rename1 `SUC (LENGTH tail)` >> Cases_on `tail` >> fs[]) >>
  qpat_assum `ALOOKUP live v = SOME chn` (mp_tac o MATCH_MP alistTheory.ALOOKUP_MEM) >>
  simp[Abbr `live`, ao_live_targets_def, MEM_FILTER, EVERY_MEM] >> strip_tac >>
  `?d. dfg_get_def (dfg_build_function g) z = SOME d /\ d.inst_opcode = ISZERO` by
    (qpat_assum `!op. MEM op (TL chn) ==> _` (qspec_then `Var z` mp_tac) >>
     simp[] >> CASE_TAC >> simp[]) >>
  drule dfgAnalysisPropsTheory.dfg_build_function_correct >> strip_tac >>
  qpat_assum `!u. MEM u (fn_insts f0) /\ u.inst_opcode = ISZERO ==> _`
    (qspec_then `prod` mp_tac) >> impl_tac >- asm_simp_tac bool_ss [] >>
  disch_then (qx_choose_then `j` strip_assume_tac) >>
  `d = j` by
    (irule venomWfPropsTheory.ssa_outputs_same_inst >> simp[GSYM fn_insts_def] >>
     qexists_tac `g` >> simp[]) >>
  qpat_x_assum `d = j` SUBST_ALL_TAC >> fs[] >>
  qpat_assum `!j x. MEM j (fn_insts g) /\ j.inst_opcode = ISZERO /\ _ ==> _`
    (qspecl_then [`j`, `x`] mp_tac) >> simp[MEM_MAP] >> metis_tac[]
QED
Resume ao_resolve_step[put]:
  qabbrev_tac `g' = ao_put i.inst_id [inst] g` >>
  `!pre post. ao_waiting f0 (truthy UNION flipped) i (pre ++ [i] ++ post) ==>
      ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i (pre ++ [inst] ++ post)` by
    (rpt gen_tac >> simp_tac bool_ss [ao_waiting_def] >> disch_then strip_assume_tac
     >- (Cases_on `pre` >> fs[] >>
         qpat_assum `inst = ao_resolve_iszero_inst live i` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
         first_assum ACCEPT_TAC) >>
     Cases_on `i.inst_opcode = ISZERO` >> fs[] >>
     `i = iz \/ i = i with inst_operands := [Var t]` by
       (qpat_assum `pre ++ [i] ++ post = _` (fn th => mp_tac (AP_TERM ``MEM (i:instruction)`` th)) >>
        simp[]) >>
     gvs[instruction_component_equality] >>
     `MEM t (fn_ir_vars f0)` by
       (PURE_REWRITE_TAC [fn_ir_vars_member] >> qexistsl_tac [`bb`, `i`] >> simp[inst_uses_def, MEM_operand_vars_eq_Var]) >>
     fs[]) >>
  `MAP (\u. (u.inst_id,u.inst_outputs)) (fn_insts g') =
    MAP (\u. (u.inst_id,u.inst_outputs)) (fn_insts g)` by
    (qpat_assum `MEM i (fn_insts g)` (strip_assume_tac o ONCE_REWRITE_RULE [MEM_SPLIT]) >>
     mp_tac (Q.INST [`front` |-> `l1`, `back` |-> `l2`, `out` |-> `[inst]`] ao_put_layout) >>
     simp[Abbr `g'`, MAP_APPEND]) >>
  `fn_inst_ids_distinct g' /\ ssa_form g'` by
    (qpat_assum `MAP _ (fn_insts g') = _` (fn th =>
       mp_tac (AP_TERM ``MAP (FST:num # string list -> num)`` th) >>
       mp_tac (AP_TERM ``FLAT o MAP (SND:num # string list -> string list)`` th)) >>
     simp[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt,
       ssa_form_def, MAP_MAP_o, combinTheory.o_DEF] >> FULL_SIMP_TAC bool_ss [algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt, ssa_form_def]) >>
  `ir_supply_covers_fn supply g'` by
    (simp_tac bool_ss [Abbr `g'`] >> irule ao_put_covers >>
     conj_tac >| [ALL_TAC, first_assum ACCEPT_TAC] >> SIMP_TAC (srw_ss()) [] >>
     `set (inst_ir_labels inst) SUBSET set (inst_ir_labels i)` by
       (qpat_assum `inst = ao_resolve_iszero_inst live i` (fn th => ONCE_REWRITE_TAC[th]) >>
        irule ao_resolve_iszero_inst_ir_labels >> first_assum ACCEPT_TAC) >>
     qpat_assum `ir_supply_covers_fn supply f0`
       (strip_assume_tac o BETA_RULE o REWRITE_RULE [ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]) >>
     `MEM i.inst_id (fn_ir_inst_ids f0)` by
       (simp[fn_ir_inst_ids_def, block_ir_inst_ids_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
        qexistsl_tac [`bb`, `i`] >> simp[]) >>
     `MEM i.inst_id supply.irs_used_inst_ids /\ i.inst_id < supply.irs_next_inst` by
       (conj_tac
        >- (qpat_assum `!e. MEM e (fn_ir_inst_ids f0) ==> MEM e _` irule >> first_assum ACCEPT_TAC) >>
        qpat_assum `!e. MEM e (fn_ir_inst_ids f0) ==> e < _` irule >> first_assum ACCEPT_TAC) >>
     SIMP_TAC (srw_ss()) [inst_ir_vars_def, SUBSET_DEF] >> rpt conj_tac
     >- (qpat_assum `inst.inst_id = i.inst_id` SUBST1_TAC >> first_assum ACCEPT_TAC)
     >- (qpat_assum `inst.inst_id = i.inst_id` SUBST1_TAC >> first_assum ACCEPT_TAC)
     >- (rpt strip_tac >> qpat_assum `!e. MEM e (fn_ir_vars f0) ==> _` (irule o BETA_RULE)
         >- (simp[fn_ir_vars_member] >> qexistsl_tac [`bb`, `i`] >> simp[] >> disj1_tac >>
             qpat_assum `inst.inst_outputs = i.inst_outputs` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
             first_assum ACCEPT_TAC) >>
         qpat_assum `set (inst_uses inst) SUBSET _` (irule o REWRITE_RULE [SUBSET_DEF, MEM]) >>
         first_assum ACCEPT_TAC) >>
     rpt strip_tac >> qpat_assum `!e. MEM e (fn_ir_labels f0) ==> _` (irule o BETA_RULE) >>
     `MEM x (inst_ir_labels i)` by
       (qpat_assum `set (inst_ir_labels inst) SUBSET _` (irule o REWRITE_RULE [SUBSET_DEF, MEM]) >>
        first_assum ACCEPT_TAC) >>
     simp[fn_ir_labels_def, block_ir_labels_def, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     disj2_tac >> qexists_tac `bb` >> simp[] >> disj2_tac >> qexists_tac `i` >> simp[]) >>
  qunabbrev_tac `g'` >> qexists_tac `truthy` >> REWRITE_TAC [SUBSET_REFL] >>
  mp_tac (Q.INST [`j` |-> `i`, `out` |-> `[inst]`, `truthy'` |-> `truthy`,
                  `supply'` |-> `supply`, `g'` |-> `ao_put i.inst_id [inst] g`] ao_put_place_inv) >>
  simp[] >> rpt strip_tac >> fs[IN_UNION] >> metis_tac[]
QED
Resume ao_resolve_step[runs]:
  qpat_assum `inst = ao_resolve_iszero_inst live i` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  qpat_assum `inst.inst_operands = _` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  rpt gen_tac >> strip_tac >>
  `!x. MEM (Var x) inst.inst_operands ==>
      ao_main_lookup (~is_truthy_inst i.inst_opcode) (lookup_var x s) (lookup_var x t)` by
    (rpt strip_tac >> `MEM x (fn_ir_vars f0)` by
       (qpat_assum `set (inst_uses inst) SUBSET _` (qspec_then `x` mp_tac o REWRITE_RULE [SUBSET_DEF, MEM]) >>
        REWRITE_TAC [inst_uses_def, MEM_operand_vars_eq_Var] >> disch_then irule >> first_assum ACCEPT_TAC) >>
     qpat_assum `!x. MEM (Var x) inst.inst_operands ==> x NOTIN flipped /\ _` (qspec_then `x` mp_tac) >>
     impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
     qpat_assum `!x. MEM (Var x) inst.inst_operands /\ _ ==> ao_value_rel _ _ _ _ _` (qspec_then `x` mp_tac) >>
     impl_tac >- (conj_tac >> first_assum ACCEPT_TAC) >>
     Cases_on `is_truthy_inst i.inst_opcode` >> Cases_on `x IN truthy` >>
     fs[ao_value_rel_def, ao_main_lookup_def] >> Cases_on `lookup_var x s` >> Cases_on `lookup_var x t` >> simp[]) >>
  conj_tac >- suspend "step" >> suspend "phi"
QED
Resume ao_resolve_step[step]:
  strip_tac >>
  drule_all (Q.INST [`dfg` |-> `dfg_build_function g`] ao_resolve_inst_step
             |> REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
                                      (ASSUME ``Abbrev (live = ao_live_targets (dfg_build_function g)
                                                           (ao_compute_fn_iszero_targets f0))``))]) >>
  qpat_x_assum `inst = ao_resolve_iszero_inst live i` (fn th => ONCE_REWRITE_TAC[GSYM th]) >>
  simp[ao_cmp_exec_chunk_single] >>
  Cases_on `step_inst k ctx i s` >> Cases_on `step_inst k ctx inst t` >>
  simp[lift_result_def, ao_same_frame_def, lookup_var_def] >> strip_tac >> simp[ao_value_rel_def]
QED
Resume ao_resolve_step[phi]:
  rpt strip_tac >>
  qpat_assum `Abbrev (live = _)` (fn live_def =>
    drule_all (Q.INST [`dfg` |-> `dfg_build_function g`] ao_resolve_phi_step
               |> REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] live_def)])) >>
  strip_tac >> qexists_tac `u` >> asm_simp_tac bool_ss [] >>
  `MEM out i.inst_outputs` by
    (qpat_x_assum `eval_one_phi s i = _` mp_tac >> simp[eval_one_phi_def, AllCaseEqs()] >> strip_tac >> fs[]) >>
  simp[ao_value_rel_def]
QED
Finalise ao_resolve_step

(* Off the comparator arm a visit is one put: no flip follows it. *)
Theorem ao_visit_one_put:
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  ~is_comparator i.inst_opcode /\ ao_alloc_fresh supply = (fr,supply') /\
  live = ao_live_targets (dfg_build_function g) targets ==>
  ao_visit ra targets (g,supply) (lbl,idx,id) =
    (ao_put id
       (ao_transform_inst
          (dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g))
          ra lbl idx live fr i) g, supply')
Proof
  strip_tac >> simp_tac bool_ss [ao_visit_def, LET_THM] >>
  asm_simp_tac bool_ss [LET_THM] >>
  qpat_x_assum `live = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qabbrev_tac `dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g)` >>
  qabbrev_tac `chunk = ao_transform_inst dfg ra lbl idx live fr i` >>
  `!xs. EVERY (\u. ~is_comparator u.inst_opcode) xs ==> ao_cmp_flip_scan dfg xs = ([],[],[])` by
    (Induct >> simp[ao_cmp_flip_scan_def]) >>
  `EVERY (\u. ~is_comparator u.inst_opcode) chunk` by
    (simp_tac bool_ss [Abbr `chunk`, ao_transform_inst_def, LET_THM] >>
     qabbrev_tac `r = ao_resolve_iszero_inst live i` >>
     `~is_comparator r.inst_opcode` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
     rpt (IF_CASES_TAC >> simp[]) >>
     `!xs. EVERY (\u. ~is_comparator u.inst_opcode) xs ==>
       EVERY (\u. ~is_comparator u.inst_opcode) (ao_post_flip_result xs)` by
       (simp[EVERY_MEM] >> rpt strip_tac >> drule ao_post_flip_result_mem >> strip_tac >>
        gvs[ao_post_flip_inst_shape] >> metis_tac[]) >>
     Cases_on `ao_opt_producer dfg r` >> simp[] >> first_x_assum irule
     >~ [`ao_opt_producer dfg r = SOME _`] >-
       (qpat_x_assum `ao_opt_producer dfg r = SOME _` mp_tac >>
        simp[ao_opt_producer_def, AllCaseEqs()] >> rpt strip_tac >> gvs[is_comparator_def]) >>
     qabbrev_tac `p = ao_pre_flip_inst r` >>
     `~is_comparator p.inst_opcode` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
     Cases_on `p.inst_opcode` >> fs[is_comparator_def, ao_peephole_inst_def] >>
     simp[ao_opt_shift_def, ao_opt_signextend_def, ao_opt_exp_def, ao_opt_addsub_def,
          ao_opt_and_def, ao_opt_muldiv_def, ao_opt_or_def, ao_opt_eq_def, is_comparator_def] >>
     rpt ((IF_CASES_TAC ORELSE BasicProvers.TOP_CASE_TAC ORELSE pairarg_tac) >>
          simp[is_comparator_def])) >>
  res_tac >> simp[ao_cmp_flip_function_supply_def]
QED

(* A comparator's visit makes the same put, then flips what it wrote. *)
Theorem ao_visit_comparator_put:
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  fn_inst_ids_distinct g /\
  is_comparator i.inst_opcode /\ ao_alloc_fresh supply = (fr,supply') /\
  live = ao_live_targets (dfg_build_function g) targets /\
  out = ao_transform_inst
          (dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g))
          ra lbl idx live fr i ==>
  ao_visit ra targets (g,supply) (lbl,idx,id) =
    ao_cmp_flip_function_supply (dfg_build_function (ao_put id out g))
      supply' out (ao_put id out g)
Proof
  strip_tac >> simp_tac (srw_ss()) [ao_visit_def, LET_THM] >>
  asm_simp_tac (srw_ss()) [LET_THM] >>
  qpat_assum `live = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  qpat_assum `out = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
  irule algebraicOptCmpScanProofsTheory.ao_visit_flip_dfg >>
  conj_tac >- first_assum ACCEPT_TAC >>
  qexistsl_tac [`fr`, `idx`, `i`, `lbl`, `live`, `ra`] >> asm_simp_tac bool_ss []
QED

(* The flip replaces the function's blocks and no other field. *)
Theorem ao_cmp_flip_function_supply_fields:
  ao_cmp_flip_function_supply dfg s insts fn = (fn',s') ==>
  ?bbs. fn' = fn with fn_blocks := bbs
Proof
  simp[ao_cmp_flip_function_supply_def, LET_THM] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> qexists_tac `fn.fn_blocks` >> fs[]) >>
  Cases_on `ao_name_inserts_supply s inserts` >> simp[ao_cmp_flip_apply_fn_def] >>
  strip_tac >> metis_tac[]
QED

(* A member of the flip's output whose id is older than the supply is the
   input's member of that id, or both are neither GAS nor INVOKE. *)
Theorem ao_cmp_flip_kept_sites:
  fn_inst_ids_distinct g /\ set out SUBSET set (fn_insts g) /\
  ao_cmp_flip_function_supply (dfg_build_function g) supply out g =
    (g',supply') /\
  MEM j (fn_insts g') /\ j.inst_id < supply.irs_next_inst ==>
  ?k. MEM k (fn_insts g) /\ k.inst_id = j.inst_id /\
      (j = k \/
       k.inst_opcode <> GAS /\ k.inst_opcode <> INVOKE /\
       j.inst_opcode <> GAS /\ j.inst_opcode <> INVOKE)
Proof
  simp[ao_cmp_flip_function_supply_def, LET_THM] >> pairarg_tac >> simp[] >>
  IF_CASES_TAC >- (strip_tac >> fs[] >> qexists_tac `j` >> simp[]) >>
  Cases_on `ao_name_inserts_supply supply inserts` >> rename1 `ao_name_inserts_supply supply inserts = (named,next)` >>
  simp[] >> rpt strip_tac >> gvs[] >> qpat_x_assum `MEM j (fn_insts _)`
    (strip_assume_tac o SIMP_RULE (srw_ss()) [algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS]) >> rename1 `MEM j (ao_cmp_flip_apply_inst flips removes named k)` >>
  `j.inst_id = k.inst_id` by (drule ao_cmp_flip_apply_inst_id_origin >> strip_tac >> drule_all algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_bound >> simp[]) >>
  qexists_tac `k` >> simp[] >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  Cases_on `ALOOKUP flips k.inst_id`
  >- (Cases_on `MEM k.inst_id removes` >- gvs[ao_cmp_flip_apply_inst_def] >>
      Cases_on `ALOOKUP named k.inst_id` >- gvs[ao_cmp_flip_apply_inst_def] >>
      rename1 `ALOOKUP named k.inst_id = SOME alloc` >> PairCases_on `alloc` >>
      drule alistTheory.ALOOKUP_MEM >> drule ao_cmp_named_origin >> rpt strip_tac >> first_x_assum drule >> strip_tac >>
      drule_all (REWRITE_RULE [GSYM algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] ao_cmp_insert_lookup_cert) >> strip_tac >> gvs[ao_cmp_flip_apply_inst_def]) >>
  rename1 `ALOOKUP flips k.inst_id = SOME action` >> PairCases_on `action` >>
  gvs[ao_cmp_flip_apply_inst_def] >> first_x_assum drule_all >> rw[is_comparator_def]
QED

(* The rewrite of a comparator writes no label. *)
Theorem ao_transform_inst_comparator_label_free:
  is_comparator inst.inst_opcode /\
  MEM out (ao_transform_inst dfg ra lbl idx live fr inst) /\
  (o2_label_positions_ok inst \/ EVERY (\op. !l. op <> Label l) inst.inst_operands) /\
  (!v chain op. ALOOKUP live v = SOME chain /\ MEM op chain ==> ~is_label_operand op) ==>
  EVERY (\op. !l. op <> Label l) out.inst_operands
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `!l. ~MEM (Label l) inst.inst_operands` by
    (qpat_x_assum `o2_label_positions_ok inst \/ _` strip_assume_tac
     >- (qpat_x_assum `is_comparator inst.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
         qpat_x_assum `o2_label_positions_ok inst` mp_tac >>
         asm_simp_tac (srw_ss()) [Once o2_label_positions_ok_def] >>
         asm_simp_tac (srw_ss()) [Once unitShapeDefsTheory.label_positions_ok_def, EVERY_MEM] >> metis_tac[stackPlanTypesTheory.is_label_operand_def]) >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  drule ao_transform_inst_labels >> disch_then drule >>
  simp[SUBSET_DEF, inst_ir_labels_def, MEM_operand_ir_labels, EVERY_MEM] >> metis_tac[]
QED

(* ao_visit_tracks at one visit, of a BALANCE or a SIGNEXTEND the producer
   arm answers.  The producer arm reads no range.  Its SELFBALANCE arm takes
   its value from f0's run, not from ao_place_producer_value: the new
   instruction reads no variable, so ao_place ties the target state to none. *)
Theorem ao_visit_producer_tracks:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME i /\
  (i.inst_opcode = BALANCE \/ i.inst_opcode = SIGNEXTEND) /\
  inst = ao_resolve_iszero_inst
           (ao_live_targets (dfg_build_function g)
              (ao_compute_fn_iszero_targets f0)) i /\
  ao_opt_producer (dfg_build_function (ao_put i.inst_id [inst] g)) inst =
    SOME out /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p =
    (g',supply') ==>
  ?truthy' flipped'.
    truthy SUBSET truthy' /\ flipped SUBSET flipped' /\
    ao_place_inv ctx f0 s0 truthy' flipped' rest g' supply'
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule_all ao_resolve_step >> strip_tac >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  qpat_assum `ao_place_inv _ _ _ _ flipped (_::rest) g supply`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM p (ao_places f0)` by metis_tac[MEM_APPEND, MEM] >>
  `?bb src. MEM bb f0.fn_blocks /\ MEM src bb.bb_instructions /\ src.inst_id = i.inst_id` by
    (PairCases_on `p` >> fs[] >> drule ao_places_member >> strip_tac >>
     fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `i = src` by
    (drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     drule_all LIST_REL_MEM_IMP >> disch_then (strip_assume_tac o BETA_RULE) >>
     rename1 `ao_place _ _ _ _ _ _ chunk` >>
     qpat_assum `ao_place _ _ _ _ _ _ chunk`
       (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
     `MEM j (fn_insts g)` by metis_tac[MEM_FLAT, MEM_fn_insts] >>
     `j = i` by metis_tac[fn_insts_id_unique] >> gvs[] >>
     qpat_x_assum `ao_waiting _ _ _ _`
       (strip_assume_tac o REWRITE_RULE [ao_waiting_def]) >> gvs[]) >>
  qpat_x_assum `i = src` (SUBST_ALL_TAC o SYM) >>
  `inst_wf i` by metis_tac[fn_inst_wf_def, MEM_fn_insts] >>
  `?y. i.inst_outputs = [y]` by
    (qpat_assum `i.inst_opcode = BALANCE \/ _` strip_assume_tac >>
     fs[inst_wf_def, LENGTH_EQ_NUM_compute]) >>
  `inst.inst_opcode = i.inst_opcode /\ inst.inst_id = i.inst_id /\
    inst.inst_outputs = i.inst_outputs` by fs[ao_resolve_iszero_inst_def] >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [inst] g)` >>
  `?a. out = [a] /\ a.inst_outputs = i.inst_outputs /\ a.inst_id = i.inst_id /\
      MEM a.inst_opcode [BALANCE;SELFBALANCE;ASSIGN]` by
    (qpat_assum `i.inst_opcode = BALANCE \/ _` strip_assume_tac >>
     qpat_x_assum `ao_opt_producer dfg inst = SOME out` mp_tac >>
     asm_simp_tac (srw_ss()) [ao_opt_producer_def, AllCaseEqs()] >> strip_tac >> gvs[]) >>
  `ao_post_flip_result [a] = [a]` by
    (Cases_on `a.inst_operands` >> simp[ao_post_flip_result_def, ao_post_flip_inst_def] >>
     Cases_on `t` >> simp[ao_post_flip_inst_def] >> Cases_on `t'` >>
     fs[ao_post_flip_inst_def, MEM]) >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,next)` >>
  `!lbl idx. ao_transform_inst dfg ra lbl idx live fr i = out` by
    (simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
     qpat_assum `inst = ao_resolve_iszero_inst _ i` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `i.inst_opcode = BALANCE \/ _` strip_assume_tac >> fs[]) >>
  `out = [inst] ==> ao_place_inv ctx f0 s0 truthy' flipped rest (ao_put i.inst_id out g) next` by
    metis_tac[ao_place_inv_fresh] >>
  `out <> [inst] ==> ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i out` by (strip_tac >>
  `?v prod. dfg_get_def dfg v = SOME prod /\ MEM (Var v) inst.inst_operands /\
      (i.inst_opcode = SIGNEXTEND /\
       (?w inner op. inst.inst_operands = [Lit w;Var v] /\ a.inst_opcode = ASSIGN /\
          a.inst_operands = [Var v] /\ prod.inst_opcode = SIGNEXTEND /\
          prod.inst_operands = [Lit inner;op] /\ inner <=+ w) \/
       i.inst_opcode = BALANCE /\ inst.inst_operands = [Var v] /\
       a.inst_opcode = SELFBALANCE /\ a.inst_operands = [] /\ prod.inst_opcode = ADDRESS)` by
    (qpat_assum `i.inst_opcode = BALANCE \/ _` strip_assume_tac >>
     qpat_x_assum `ao_opt_producer dfg inst = SOME out` mp_tac >>
     asm_simp_tac (srw_ss()) [ao_opt_producer_def, AllCaseEqs()] >> rpt strip_tac >> gvs[] >>
     metis_tac[MEM]) >>
  `MEM inst (fn_insts (ao_put i.inst_id [inst] g))` by metis_tac[ao_put_member, MEM] >>
  `v NOTIN truthy' UNION flipped` by
    (qpat_assum `ao_place_inv _ _ _ truthy' flipped rest (ao_put _ _ _) supply`
      (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
     res_tac >> gvs[is_truthy_inst_def]) >>
  `def_available_at f0 bb (SOME i) v` by
    (qpat_assum `inst = ao_resolve_iszero_inst _ i` (mp_tac o AP_TERM ``\u:instruction. u.inst_operands``) >>
     simp_tac (srw_ss()) [ao_resolve_iszero_inst_def] >>
     disch_then (fn eq => qpat_assum `MEM (Var v) inst.inst_operands` (mp_tac o REWRITE_RULE [eq])) >>
     simp_tac (srw_ss()) [MEM_MAP] >> disch_then (qx_choose_then `orig` strip_assume_tac) >>
     irule ao_live_resolved_available >> asm_simp_tac bool_ss [] >>
     qexistsl_tac [`dfg_build_function g`, `orig`, `i.inst_opcode`] >>
     simp[Abbr `live`] >> rpt strip_tac >>
     qpat_assum `wf_ssa f0` (mp_tac o REWRITE_RULE [wf_ssa_def, def_dominates_uses_def]) >>
     strip_tac >> first_x_assum (qspecl_then [`bb`, `i`] mp_tac) >>
     simp[is_phi_inst_def] >> metis_tac[]) >>
  `MEM v (fn_ir_vars f0)` by (fs[def_available_at_def, fn_ir_vars_member] >> qexistsl_tac [`def_bb`,`def_inst`] >> simp[]) >>
  `!n k s t. ao_source_prefix ctx f0 s0 n k F s /\ ao_same_frame s t /\
     (a.inst_opcode = ASSIGN ==> lookup_var v t = lookup_var v s) /\ (!e. step_inst k ctx i s <> Error e) /\
     lookup_block s.vs_current_bb f0.fn_blocks = SOME bb /\ get_instruction bb s.vs_inst_idx = SOME i ==>
     lift_result (\s' t'. ao_same_frame s' t' /\ !x. MEM x i.inst_outputs ==>
                ao_value_rel truthy flipped x (lookup_var x s') (lookup_var x t'))
       (execution_equiv UNIV) (execution_equiv UNIV)
        (step_inst k ctx i s) (ao_cmp_exec_chunk k ctx [a] t)` by
  (rpt gen_tac >> strip_tac >>
  `lift_result (\u w. ao_same_frame u w /\ !x. MEM x i.inst_outputs ==> lookup_var x u = lookup_var x w)
     (execution_equiv UNIV) (execution_equiv UNIV) (step_inst k ctx i s) (step_inst k ctx inst s)` by
    (mp_tac (Q.INST [`dfg` |-> `dfg_build_function g`, `t` |-> `s`] ao_resolve_inst_step) >>
     asm_simp_tac (srw_ss()) [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0))``)),
       ao_same_frame_def, stateEquivPropsTheory.state_equiv_refl, is_truthy_inst_def, ao_main_lookup_def] >>
     impl_tac >- first_assum ACCEPT_TAC >> simp[]) >>
  `y NOTIN flipped` by
    (strip_tac >> qpat_assum `!x. x IN flipped ==> _` drule >> strip_tac >> rename1 `MEM j (fn_insts f0)` >>
     `MEM i (fn_insts f0)` by metis_tac[MEM_fn_insts] >>
     `j = i` by (MATCH_MP_TAC (Q.SPECL [`f0`,`j`,`i`,`y`] allocaRemapSSATheory.ssa_unique_output) >> fs[wf_ssa_def]) >> fs[]) >>
  Cases_on `lookup_var v s`
  >- (`step_inst k ctx inst s = Error "undefined operand"` by
        (simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def, exec_read1_def, eval_operand_def] >> fs[]) >>
      metis_tac[analysisSimProofsBaseTheory.lift_result_error_left]) >>
  rename1 `lookup_var v s = SOME value` >>
  qpat_x_assum `lift_result _ _ _ _ (step_inst k ctx inst s)` mp_tac >>
  Cases_on `step_inst k ctx i s` >>
  simp[step_inst_non_invoke, step_inst_base_opcode_eqs, exec_pure2_def, exec_read1_def,
       eval_operand_def] >> fs[lift_result_def] >> strip_tac >>
  mp_tac (Q.INST [`g` |-> `ao_put i.inst_id [inst] g`, `reader` |-> `inst`, `v` |-> `v`, `t` |-> `s`,
    `producer` |-> `prod`, `truthy` |-> `truthy'`, `value` |-> `value`] ao_place_producer_value) >>
  simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def] (ASSUME ``Abbrev (dfg = dfg_build_function (ao_put i.inst_id [inst] g))``))] >>
  asm_simp_tac (srw_ss()) [ao_value_rel_def, ao_main_lookup_def,
    ao_same_frame_def, stateEquivPropsTheory.state_equiv_refl] >>
  impl_tac >- (qpat_assum `inst = ao_resolve_iszero_inst live i` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
               first_assum ACCEPT_TAC) >> strip_tac >>
  `s.vs_call_ctx = t.vs_call_ctx /\ s.vs_accounts = t.vs_accounts` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def] >>
  simp[ao_cmp_exec_chunk_single, step_inst_non_invoke, step_inst_base_opcode_eqs,
       exec_read0_def, eval_operand_def] >> fs[lift_result_def] >>
  TRY (qpat_x_assum `!outer. inner <=+ outer ==> _` (qspec_then `w` mp_tac) >> simp[] >> strip_tac) >>
  `w2w (w2w t.vs_call_ctx.cc_address : bytes32) = t.vs_call_ctx.cc_address` by wordsLib.WORD_DECIDE_TAC >>
  fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, stateFrameTheory.execution_frame_def,
     lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE]) >>
  simp[ao_place_def, is_terminator_def, EL_CONS, ao_value_rel_def, ao_main_lookup_def,
       DISJ_IMP_THM, FORALL_AND_THM] >> fs[inst_wf_def] >> rpt strip_tac >>
  `v NOTIN truthy` by metis_tac[SUBSET_DEF] >>
  qpat_assum `!n k s t. ao_source_prefix _ _ _ _ _ _ _ /\ _ ==> _`
    (qspecl_then [`n`,`k`,`s`,`t`] mp_tac) >> fs[ao_value_rel_def, ao_main_lookup_def]) >>
  PairCases_on `p` >> fs[] >>
  `~is_comparator i.inst_opcode` by fs[is_comparator_def] >>
  `g' = ao_put i.inst_id out g /\ supply' = next` by
    (mp_tac (Q.INST [`id` |-> `p2`, `lbl` |-> `p0`, `idx` |-> `p1`,
       `supply'` |-> `next`, `targets` |-> `ao_compute_fn_iszero_targets f0`] ao_visit_one_put) >>
     asm_simp_tac bool_ss [Abbr `live`] >>
     qpat_assum `inst = _` (fn th => PURE_REWRITE_TAC [GSYM th]) >>
     qpat_assum `Abbrev (dfg = _)` (fn th => PURE_REWRITE_TAC
       [GSYM (REWRITE_RULE [markerTheory.Abbrev_def, ASSUME ``i.inst_id = p2``] th)]) >>
     simp[]) >>
  qpat_x_assum `g' = _` SUBST_ALL_TAC >> qpat_x_assum `supply' = _` SUBST_ALL_TAC >>
  (Cases_on `out = [inst]`
   >- (qexistsl_tac [`truthy'`,`flipped`] >> simp[SUBSET_REFL] >> metis_tac[])
   >- (`a.inst_opcode <> BALANCE /\ (a.inst_opcode = SELFBALANCE ==> a.inst_operands = [])` by
        (conj_tac >> strip_tac >> Cases_on `i.inst_opcode = BALANCE` >>
         qpat_x_assum `ao_opt_producer dfg inst = SOME _` mp_tac >>
         asm_simp_tac (srw_ss()) [ao_opt_producer_def, AllCaseEqs()] >> rpt strip_tac >> gvs[]) >>
      qexistsl_tac [`truthy`,`flipped`] >> simp[] >>
      `MEM i (fn_insts f0)` by metis_tac[MEM_fn_insts] >>
      mp_tac (Q.INST [`lbl` |-> `p0`, `idx` |-> `p1`, `id` |-> `i.inst_id`, `supply'` |-> `next`,
        `targets` |-> `live`, `dfg0` |-> `dfg_build_function g`,
        `g'` |-> `ao_put i.inst_id out g`, `rest` |-> `(p0,p1,i.inst_id)::rest`]
        ao_place_inv_put_supply) >>
      asm_simp_tac bool_ss [Abbr `live`] >> strip_tac >>
      mp_tac (Q.INST [`p` |-> `(p0,p1,i.inst_id)`, `lbl` |-> `p0`, `idx` |-> `p1`,
        `supply'` |-> `next`, `j` |-> `i`, `dfg0` |-> `dfg_build_function g`,
        `targets` |-> `ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)`]
        ao_place_inv_put_reads) >>
      asm_simp_tac bool_ss [pairTheory.SND] >> strip_tac >>
      `!pre post. ao_waiting f0 (truthy UNION flipped) i (pre ++ [i] ++ post) ==>
        ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i (pre ++ out ++ post)` by
        (mp_tac (Q.INST [`lbl` |-> `p0`, `idx` |-> `p1`, `id` |-> `p2`, `j` |-> `i`]
           ao_place_inv_slot) >> asm_simp_tac bool_ss [] >> rpt strip_tac >>
         `pre ++ [i] ++ post = [i]` by (fs[] >> res_tac >> gvs[]) >>
         qpat_x_assum `pre ++ [i] ++ post = [i]`
           (strip_assume_tac o SIMP_RULE (srw_ss()) [APPEND_EQ_SING]) >> simp[] >> metis_tac[]) >>
      irule ao_put_place_inv >> asm_simp_tac bool_ss [] >>
      qexistsl_tac [`bb`, `g`, `i`, `i`, `out`, `(p0,p1,i.inst_id)`, `supply`, `truthy`] >>
      fs[MEM, is_truthy_inst_def] >> res_tac >> fs[] >> metis_tac[]))
QED

(* The EXTCODESIZE arm: the visit is the resolve. *)
Theorem ao_visit_extcodesize_tracks:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME i /\
  i.inst_opcode = EXTCODESIZE /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
  ?truthy'.
    truthy SUBSET truthy' /\
    ao_place_inv ctx f0 s0 truthy' flipped rest g' supply'
Proof
  strip_tac >> PairCases_on `p` >> fs[] >> drule venomInstTheory.FIND_P >> simp[] >> strip_tac >>
  Cases_on `ao_alloc_fresh supply` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  `~is_comparator i.inst_opcode` by fs[is_comparator_def] >>
  `ao_transform_inst (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g))
    ra p0 p1 live q i = [ao_resolve_iszero_inst live i]` by
    (irule ao_transform_inst_extcodesize_singleton >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `Abbrev (live = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >> drule_all ao_visit_one_put >>
  disch_then (qspecl_then [`ra`,`p0`,`p1`] mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`p` |-> `(p0,p1,i.inst_id)`,
    `inst` |-> `ao_resolve_iszero_inst (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)) i`] ao_resolve_step) >> simp[] >> strip_tac >>
  qexists_tac `truthy'` >> simp[] >> irule ao_place_inv_fresh >> metis_tac[]
QED

(* The peephole arm, where the producer arm gives no answer. *)
Theorem ao_visit_peephole_tracks:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_ranges_sound ctx f0 s0 ra /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME i /\
  MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ] /\
  inst = ao_resolve_iszero_inst
           (ao_live_targets (dfg_build_function g)
              (ao_compute_fn_iszero_targets f0)) i /\
  ao_opt_producer (dfg_build_function (ao_put i.inst_id [inst] g)) inst =
    NONE /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
  ?truthy'.
    truthy SUBSET truthy' /\
    ao_place_inv ctx f0 s0 truthy' flipped rest g' supply'
Proof
  PairCases_on `p` >> simp_tac bool_ss [pairTheory.SND] >>
  disch_then (strip_assume_tac o BETA_RULE) >>
  drule_all ao_place_inv_slot >> strip_tac >>
  rename1 `get_instruction bb idx = SOME src` >>
  `i = src` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >> simp[MEM] >> strip_tac >> fs[]) >>
  qpat_x_assum `i = src` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `bb.bb_label = p0` (SUBST_ALL_TAC o SYM) >>
  qpat_x_assum `i.inst_id = p2` (SUBST_ALL_TAC o SYM) >>
  `~is_comparator i.inst_opcode /\ ~is_truthy_inst i.inst_opcode /\ i.inst_opcode <> ISZERO /\ i.inst_opcode <> ASSERT` by
    (qpat_x_assum `MEM i.inst_opcode _` mp_tac >>
     simp[is_comparator_def] >> strip_tac >> fs[is_truthy_inst_def]) >>
  `MEM i bb.bb_instructions /\ MEM i (fn_insts f0)` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM, MEM_fn_insts]) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [inst] g)` >>
  `inst = ao_resolve_iszero_inst live i /\ ao_opt_producer dfg inst = NONE` by
    simp[Abbr `live`, Abbr `dfg`] >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fresh,next_supply)` >>
  qabbrev_tac `out = ao_transform_inst dfg ra bb.bb_label idx live fresh i` >>
  `g' = ao_put i.inst_id out g /\ supply' = next_supply` by
    (mp_tac (Q.INST [`targets` |-> `ao_compute_fn_iszero_targets f0`,
        `lbl` |-> `bb.bb_label`, `id` |-> `i.inst_id`, `fr` |-> `fresh`,
        `supply'` |-> `next_supply`] ao_visit_one_put) >>
     fs[Abbr `dfg`, Abbr `live`, Abbr `out`] >> metis_tac[]) >>
  qpat_x_assum `supply' = next_supply` SUBST_ALL_TAC >>
  qabbrev_tac `truthy' = if i.inst_opcode = OR /\ ao_all_truthy dfg i
                        then truthy UNION set i.inst_outputs else truthy` >>
  `truthy SUBSET truthy'` by (simp[Abbr `truthy'`] >> CASE_TAC >> simp[]) >>
  `ao_place ctx f0 s0 (ao_value_rel truthy' flipped) bb i out` by
    (mp_tac (Q.INST [`fr` |-> `fresh`, `supply'` |-> `next_supply`] ao_peephole_place) >>
     simp_tac bool_ss [Abbr `truthy'`, Abbr `out`] >> impl_tac
     >- (fs[Abbr `live`, Abbr `dfg`] >> first_assum ACCEPT_TAC) >>
     fs[Abbr `dfg`, Abbr `live`]) >>
  qpat_assum `Abbrev (out = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  qpat_assum `Abbrev (live = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  drule_all ao_place_inv_put_supply >> strip_tac >>
  `!u x. MEM u out /\ MEM (Var x) u.inst_operands ==>
     (x IN truthy UNION flipped ==> is_truthy_inst u.inst_opcode \/ u.inst_opcode = ASSIGN) /\
     (u.inst_opcode = ISZERO ==> x NOTIN flipped)` by
    (drule_all (SIMP_RULE bool_ss [pairTheory.SND]
       (Q.INST [`p` |-> `(bb.bb_label,idx,i.inst_id)`, `j` |-> `i`,
                `out` |-> `out`, `targets` |-> `live`]
               ao_place_inv_put_reads)) >>
     qpat_assum `out = _` (PURE_REWRITE_TAC o single) >>
     qpat_assum `live = _` (PURE_REWRITE_TAC o single) >>
     disch_then (ACCEPT_TAC o CONJUNCT2)) >>
  qexists_tac `truthy'` >> conj_tac >- first_assum ACCEPT_TAC >>
  mp_tac (Q.INST [`p` |-> `(bb.bb_label,idx,i.inst_id)`, `j` |-> `i`,
                 `supply'` |-> `next_supply`] ao_put_place_inv) >>
  simp_tac bool_ss [pairTheory.SND] >>
  impl_tac >- (
    rpt conj_tac >> TRY (first_assum ACCEPT_TAC) >> TRY (REFL_TAC)
    >- (rpt strip_tac >>
        `pre ++ [i] ++ post = [i]` by metis_tac[] >>
        pop_assum mp_tac >> Cases_on `pre` >> Cases_on `post` >>
        simp_tac (srw_ss()) [APPEND_eq_NIL] >> first_assum ACCEPT_TAC)
    >- (strip_tac >> metis_tac[])
    >- (simp_tac (srw_ss()) [Abbr `truthy'`, IN_UNION, COND_RAND] >>
        reverse (Cases_on `i.inst_opcode = OR /\ ao_all_truthy dfg i`)
        >- simp_tac (srw_ss()) [ASSUME ``~(i.inst_opcode = OR /\ ao_all_truthy dfg i)``] >>
        simp_tac (srw_ss()) [ASSUME ``i.inst_opcode = OR /\ ao_all_truthy dfg i``] >>
        rpt strip_tac >- metis_tac[] >>
        `!u. MEM u (fn_insts (ao_put i.inst_id [inst] g)) /\
             MEM (Var x) u.inst_operands ==> is_truthy_inst u.inst_opcode` by
          (qpat_assum `i.inst_opcode = OR /\ _` (mp_tac o CONJUNCT2) >>
           simp_tac (srw_ss()) [Abbr `dfg`, ao_all_truthy_def, EVERY_MEM] >>
           Cases_on `i.inst_outputs` >> simp_tac (srw_ss()) [] >>
           Cases_on `t` >> simp_tac (srw_ss()) [] >>
           `x = h` by metis_tac[MEM] >>
           metis_tac[dfgAnalysisPropsTheory.dfg_build_function_uses_complete, MEM_operand_vars_eq_Var]) >>
        `~MEM (Var x) inst.inst_operands` by
          metis_tac[ao_put_member, MEM, ao_resolve_iszero_inst_fields] >>
        `~MEM u out` by
          (strip_tac >>
           `MEM x (fn_ir_vars f0)` by metis_tac[fn_ir_vars_member, MEM_fn_insts] >>
           `fresh "xor" = fresh "not" /\ x <> SND (fresh "not") /\ x <> SND (fresh "iz")` by
             (mp_tac (Q.SPECL [`supply`, `set (fn_ir_vars f0)`, `fresh`, `next_supply`]
               algebraicOptMainLayoutProofsTheory.ao_alloc_fresh_scalar_separation) >>
              qpat_assum `ir_supply_covers_fn supply f0` (mp_tac o
                SIMP_RULE (srw_ss()) [ir_supply_covers_fn_def, list_subset_def, EVERY_MEM]) >>
              simp[SUBSET_DEF] >> metis_tac[]) >>
           `ao_rewrite_layout i fresh out` by metis_tac[ao_transform_inst_layout] >>
           qpat_x_assum `MEM u out` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
           qpat_x_assum `u = EL _ out` SUBST_ALL_TAC >>
           qpat_assum `out = _` (fn eq => drule_all (REWRITE_RULE [GSYM eq,
             GSYM (ASSUME ``inst = ao_resolve_iszero_inst live i``)]
             (Q.INST [`inst` |-> `i`, `targets` |-> `live`, `lbl` |-> `bb.bb_label`,
                      `fr` |-> `fresh`]
              algebraicOptChunkDominanceTheory.ao_transform_inst_chunk_use))) >>
           strip_tac >>
           qpat_x_assum `out = ao_transform_inst _ _ _ _ _ _ _` kall_tac >>
           qpat_x_assum `Abbrev (out = _)` kall_tac >>
           qpat_x_assum `ao_rewrite_layout _ _ _` mp_tac >>
           qpat_x_assum `MEM x (EL h out).inst_outputs` mp_tac >>
           qpat_x_assum `n < LENGTH out` mp_tac >>
           simp_tac (srw_ss()) [ao_rewrite_layout_def, MAP_EQ_CONS, MAP_EQ_NIL, PULL_EXISTS] >>
           rpt strip_tac >> qpat_x_assum `out = _` SUBST_ALL_TAC >>
           qpat_x_assum `n < LENGTH _` (assume_tac o SIMP_RULE (srw_ss()) []) >>
           rpt (qpat_x_assum `[SND (fresh _)] = _.inst_outputs` (assume_tac o SYM)) >>
           `h = 0 \/ h = 1` by decide_tac >>
           qpat_x_assum `MEM x (EL h _).inst_outputs` mp_tac >>
           qpat_x_assum `h < n` mp_tac >> simp[] >> decide_tac) >>
        drule venomInstTheory.FIND_MEM >> strip_tac >>
        qpat_assum `MEM i (fn_insts g)` (strip_assume_tac o REWRITE_RULE [MEM_SPLIT]) >>
        drule_all (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND] (Q.INST [`out` |-> `out`] ao_put_insts)) >>
        drule_all (PURE_REWRITE_RULE [GSYM APPEND_ASSOC, APPEND] (Q.INST [`out` |-> `[inst]`] ao_put_insts)) >>
        strip_tac >> strip_tac >>
        `MEM u (fn_insts (ao_put i.inst_id [inst] g))` by metis_tac[MEM_APPEND, MEM] >>
        metis_tac[])) >>
  qpat_assum `g' = ao_put _ _ _` (fn th => simp_tac bool_ss [th])
QED

(* The identity arm: every opcode no rule rewrites.  The visit is the
   resolve. *)
Theorem ao_visit_identity_tracks:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped (p::rest) g supply /\
  FIND (\i. i.inst_id = SND (SND p)) (fn_insts g) = SOME i /\
  ~is_comparator i.inst_opcode /\
  ~MEM i.inst_opcode
    [BALANCE; EXTCODESIZE; SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND;
     MUL; Div; SDIV; Mod; SMOD; OR; EQ] /\
  ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) p = (g',supply') ==>
  ?truthy'.
    truthy SUBSET truthy' /\
    ao_place_inv ctx f0 s0 truthy' flipped rest g' supply'
Proof
  strip_tac >> PairCases_on `p` >> fs[] >> drule venomInstTheory.FIND_P >> simp[] >> strip_tac >>
  Cases_on `ao_alloc_fresh supply` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  `ao_transform_inst (dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live i] g))
    ra p0 p1 live q i = [ao_resolve_iszero_inst live i]` by
    (Cases_on `i.inst_opcode = ISZERO`
     >- (`inst_wf i` by (drule_all ao_place_inv_wf >> fs[fn_inst_wf_def] >>
                         metis_tac[venomInstTheory.FIND_MEM, fn_insts_mem_block]) >>
         `?op. i.inst_operands = [op]` by
           (qpat_x_assum `inst_wf i` mp_tac >>
            qpat_assum `i.inst_opcode = ISZERO` (fn th => simp[inst_wf_def, th, LENGTH_EQ_1]) >> metis_tac[]) >>
         `ao_resolve_iszero_inst live i = i` by
           simp[ao_resolve_iszero_inst_def, algebraicOptIszeroPreservationProofsTheory.ao_resolve_iszero_self, instruction_component_equality] >>
         metis_tac[algebraicOptIszeroPreservationProofsTheory.ao_transform_iszero]) >>
     irule ao_transform_inst_residual_singleton >> fs[MEM, is_comparator_def]) >>
  qpat_x_assum `Abbrev (live = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >> drule_all ao_visit_one_put >>
  disch_then (qspecl_then [`ra`,`p0`,`p1`] mp_tac) >> simp[] >> strip_tac >> gvs[] >>
  mp_tac (Q.INST [`p` |-> `(p0,p1,i.inst_id)`,
    `inst` |-> `ao_resolve_iszero_inst (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)) i`] ao_resolve_step) >> simp[] >> strip_tac >>
  qexists_tac `truthy'` >> simp[] >> irule ao_place_inv_fresh >> metis_tac[]
QED

(* The first half of the comparator visit: the put alone, before the flip.  The
   last clause is what the flip asks of the chunk put. *)
Theorem ao_comparator_put_inv:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_ranges_sound ctx f0 s0 ra /\
  ao_place_inv ctx f0 s0 truthy flipped ((lbl,idx,id)::rest) g supply /\
  FIND (\i. i.inst_id = id) (fn_insts g) = SOME i /\
  is_comparator i.inst_opcode /\
  ao_alloc_fresh supply = (fr,supply') /\
  live = ao_live_targets (dfg_build_function g)
           (ao_compute_fn_iszero_targets f0) /\
  dfg = dfg_build_function (ao_put id [ao_resolve_iszero_inst live i] g) /\
  out = ao_transform_inst dfg ra lbl idx live fr i ==>
  ao_place_inv ctx f0 s0 truthy flipped rest (ao_put id out g) supply' /\
  (!u. MEM u out /\ is_comparator u.inst_opcode ==> u.inst_id = id) /\
  ?bb b chunks.
       MEM (bb,b) (ZIP (f0.fn_blocks,(ao_put id out g).fn_blocks)) /\
       b.bb_instructions = FLAT chunks /\
       LIST_REL (\src c.
         ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb src c /\
         (MEM src.inst_id (MAP (SND o SND) rest) ==>
            ao_waiting f0 (truthy UNION flipped) src c))
         bb.bb_instructions chunks /\
       MEM (i,out) (ZIP (bb.bb_instructions,chunks))
Proof
  strip_tac >> drule_all ao_place_inv_slot >> strip_tac >>
  REWRITE_TAC [CONJ_ASSOC] >> reverse conj_tac >-
    (rename1 `get_instruction bb idx = SOME src` >>
     `i = src` by gvs[is_comparator_def] >>
     `MEM src bb.bb_instructions` by
       (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
     qpat_x_assum `i = src` (SUBST_ALL_TAC o SYM) >>
     `MEM i (fn_insts f0)` by metis_tac[MEM_fn_insts] >>
     `ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i out` by
       (mp_tac (Q.INST [`dfg0` |-> `dfg_build_function g`] ao_comparator_place) >>
        asm_simp_tac bool_ss [] >> metis_tac[]) >>
     mp_tac (Q.INST [`targets` |-> `live`, `dfg0` |-> `dfg_build_function g`,
       `g'` |-> `ao_put id out g`, `rest` |-> `(lbl,idx,id)::rest`]
       ao_place_inv_put_supply) >> asm_simp_tac bool_ss [] >> strip_tac >>
     mp_tac (Q.INST [`p` |-> `(lbl,idx,id)`, `j` |-> `i`, `targets` |-> `live`,
       `dfg0` |-> `dfg_build_function g`] ao_place_inv_put_reads) >>
     asm_simp_tac bool_ss [pairTheory.SND] >> strip_tac >>
     mp_tac (Q.INST [`bb` |-> `bb`, `g` |-> `g`, `i` |-> `i`, `j` |-> `i`,
       `out` |-> `out`, `p` |-> `(lbl,idx,id)`, `truthy'` |-> `truthy`,
       `supply` |-> `supply`, `g'` |-> `ao_put id out g`] ao_put_place_inv_chunk) >>
     impl_tac
     >- (asm_simp_tac bool_ss [SUBSET_REFL, pairTheory.SND] >> rpt conj_tac
         >~ [`ao_waiting _ _ _ (_ ++ [_] ++ _) ==> _`] >-
           (rpt strip_tac >> `pre ++ [i] ++ post = [i]` by fs[is_comparator_def] >>
            gvs[APPEND_EQ_SING]) >>
         fs[is_comparator_def] >> metis_tac[]) >>
     strip_tac >> `pre ++ [i] ++ post = [i]` by fs[is_comparator_def] >>
     gvs[APPEND_EQ_SING] >> metis_tac[]) >>
  rename1 `get_instruction bb idx = SOME src` >>
  `i = src` by gvs[is_comparator_def] >>
  `MEM i (fn_insts g)` by metis_tac[venomInstTheory.FIND_MEM] >>
  `MEM src bb.bb_instructions` by
    (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[EL_MEM]) >>
  `MEM src (fn_insts f0)` by metis_tac[MEM_fn_insts] >>
  qpat_x_assum `i = src` (SUBST_ALL_TAC o SYM) >>
  drule algebraicOptSupplyProofsTheory.ao_alloc_fresh_props >> strip_tac >>
  `ao_rewrite_layout i fr out` by metis_tac[ao_transform_inst_layout] >>
  `set (inst_ir_vars i) SUBSET set supply.irs_used_vars` by
    (fs[ao_place_inv_def, ao_fold_shape_def] >> metis_tac[ao_cmp_covered_inst_vars]) >>
  reverse conj_tac
  >- (rpt strip_tac >>
      `u.inst_outputs = i.inst_outputs` by
        (qpat_assum `out = _` (fn eq => mp_tac (PART_MATCH rand
          algebraicOptCmpProvenanceProofsTheory.ao_transform_inst_comparator_outputs (rhs (concl eq))
          |> REWRITE_RULE [GSYM eq, EVERY_MEM] |> Q.SPEC `u`)) >> asm_simp_tac bool_ss []) >>
      `MEM (u.inst_id,u.inst_outputs) (MAP (\u. (u.inst_id,u.inst_outputs)) out)` by
        (simp_tac (srw_ss()) [MEM_MAP] >> qexists_tac `u` >> asm_simp_tac bool_ss []) >>
      gvs[ao_rewrite_layout_def, inst_ir_vars_def, SUBSET_DEF] >> metis_tac[]) >>
  `ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i out` by
    (mp_tac (Q.INST [`dfg0` |-> `dfg_build_function g`] ao_comparator_place) >>
     asm_simp_tac bool_ss [] >> metis_tac[]) >>
  mp_tac (Q.INST [`targets` |-> `live`, `dfg0` |-> `dfg_build_function g`,
    `g'` |-> `ao_put id out g`, `rest` |-> `(lbl,idx,id)::rest`]
    ao_place_inv_put_supply) >> asm_simp_tac bool_ss [] >> strip_tac >>
  irule ao_put_place_inv >> asm_simp_tac bool_ss [] >>
  qexistsl_tac [`bb`, `g`, `i`, `i`, `out`, `(lbl,idx,id)`, `supply`, `truthy`] >>
  asm_simp_tac bool_ss [SUBSET_REFL, pairTheory.SND] >> rpt conj_tac
  >~ [`ao_waiting _ _ _ (_ ++ [_] ++ _) ==> _`] >-
    (rpt strip_tac >> `pre ++ [i] ++ post = [i]` by fs[is_comparator_def] >>
     gvs[APPEND_EQ_SING]) >>
  mp_tac (Q.INST [`p` |-> `(lbl,idx,id)`, `j` |-> `i`, `targets` |-> `live`,
    `dfg0` |-> `dfg_build_function g`] ao_place_inv_put_reads) >>
  asm_simp_tac bool_ss [pairTheory.SND] >> fs[is_comparator_def] >> metis_tac[]
QED

(* The second half, the flip over the function after the put.  i is f0's
   instruction at the visited place and out the chunk that stands there. *)

Triviality ao_named_inserts_extend:
  !inserts s named t. ao_name_inserts_supply s inserts = (named,t) ==>
    ir_supply_extends s t /\
    !a out id v. MEM (a,out,id,v) named ==> MEM id t.irs_used_inst_ids
Proof
  Induct >> simp[ao_name_inserts_supply_def, ir_supply_extends_refl] >>
  rpt gen_tac >> PairCases_on `h` >> Cases_on `fresh_inst_id s` >>
  rename1 `fresh_inst_id s = (id,s1)` >> Cases_on `fresh_ir_var s1` >>
  rename1 `fresh_ir_var s1 = (v,s2)` >> Cases_on `ao_name_inserts_supply s2 inserts` >>
  simp[ao_name_inserts_supply_def] >> strip_tac >> first_x_assum drule >>
  drule fresh_inst_id_ir_supply_extends >> drule fresh_ir_var_ir_supply_extends >>
  simp[MEM, pairTheory.FORALL_PROD] >> rpt strip_tac
  >- metis_tac[ir_supply_extends_trans] >>
  gvs[fresh_inst_id_def, ir_supply_extends_def, list_subset_def, EVERY_MEM] >> metis_tac[]
QED

(* The flip's supply after it: well formed, an extension of the one before, and
   covering the function the flip gives. *)
Theorem ao_cmp_flip_function_supply_covers:
  ir_supply_inst_ok s /\ ir_supply_covers_fn s fn /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_function_supply (dfg_build_function fn) s insts fn = (fn',s') ==>
  ir_supply_inst_ok s' /\ ir_supply_extends s s' /\
  ir_supply_covers_fn s' fn'
Proof
  strip_tac >> Cases_on `ao_cmp_flip_scan (dfg_build_function fn) insts` >>
  PairCases_on `r` >> rename1 `ao_cmp_flip_scan _ _ = (flips,removes,inserts)` >>
  Cases_on `NULL flips` >- gvs[ao_cmp_flip_function_supply_def, ir_supply_extends_refl] >>
  Cases_on `ao_name_inserts_supply s inserts` >>
  rename1 `ao_name_inserts_supply s inserts = (named,t)` >>
  gvs[ao_cmp_flip_function_supply_def] >>
  drule_all ao_cmp_named_supply_contract >> strip_tac >>
  drule ao_named_inserts_extend >> strip_tac >>
  rpt conj_tac >- first_assum ACCEPT_TAC >- first_assum ACCEPT_TAC >>
  qabbrev_tac `changed = ao_cmp_flip_apply_fn flips removes named fn` >>
  `!j. MEM j (fn_insts changed) ==> ?i. MEM i (fn_insts fn) /\
    MEM j (ao_cmp_flip_apply_inst flips removes named i)` by
    simp[Abbr `changed`, algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts,
         MEM_FLAT, MEM_MAP, PULL_EXISTS, CONJ_COMM] >>
  `changed.fn_name = fn.fn_name /\ MAP (\b. b.bb_label) changed.fn_blocks =
     MAP (\b. b.bb_label) fn.fn_blocks` by
    simp[Abbr `changed`, ao_cmp_flip_apply_fn_def, MAP_MAP_o, combinTheory.o_DEF] >>
  fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_inst_ids_def,
     block_ir_inst_ids_def, GSYM venomInstIdsPropsTheory.fn_insts_blocks_map_id,
     fn_ir_vars_def, blocks_ir_vars_flat, fn_ir_labels_def, blocks_ir_labels_mem,
     GSYM fn_insts_def, ir_supply_extends_def, ir_supply_inst_ok_def,
     MEM_MAP, MEM_FLAT, PULL_EXISTS] >>
  `!j. MEM j (fn_insts changed) ==> MEM j.inst_id s'.irs_used_inst_ids` by
    (rpt strip_tac >> qpat_assum `!j. MEM j (fn_insts changed) ==> _` drule >>
     strip_tac >> drule ao_cmp_flip_apply_inst_id_origin >> strip_tac >>
     imp_res_tac alistTheory.ALOOKUP_MEM >> metis_tac[unitLabelMapIdentityTheory.fn_insts_MEM]) >>
  `!j. MEM j (fn_insts changed) ==>
      (!x. MEM x (inst_ir_vars j) ==> MEM x s'.irs_used_vars) /\
      (!x. MEM x (inst_ir_labels j) ==> MEM x s'.irs_used_labels)` by
    (gen_tac >> strip_tac >>
     qpat_assum `!j. MEM j (fn_insts changed) ==> ?i. _` drule >> strip_tac >>
     Cases_on `ALOOKUP flips i.inst_id`
     >- (Cases_on `MEM i.inst_id removes`
         >- (gvs[ao_cmp_flip_apply_inst_def, inst_ir_vars_def, inst_ir_labels_def, inst_uses_def] >>
             metis_tac[]) >>
         Cases_on `ALOOKUP named i.inst_id`
         >- (gvs[ao_cmp_flip_apply_inst_def] >> metis_tac[]) >>
         rename1 `ALOOKUP named i.inst_id = SOME info` >> PairCases_on `info` >>
         imp_res_tac alistTheory.ALOOKUP_MEM >>
         drule ao_cmp_named_origin >> disch_then drule >> strip_tac >>
         drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_insert_origin >> strip_tac >>
         gvs[ao_cmp_flip_apply_inst_def, SUBSET_DEF, inst_ir_vars_def, inst_ir_labels_def,
             inst_uses_def, MEM_operand_ir_labels, MEM_operand_vars_eq_Var] >> metis_tac[MEM]) >>
     rename1 `ALOOKUP flips i.inst_id = SOME info` >> PairCases_on `info` >>
     imp_res_tac alistTheory.ALOOKUP_MEM >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
     gvs[ao_cmp_flip_apply_inst_def, SUBSET_DEF, inst_ir_vars_def, inst_ir_labels_def,
         inst_uses_def, MEM_operand_ir_labels, MEM_operand_vars_eq_Var] >> metis_tac[MEM]) >>
  metis_tac[MEM_fn_insts, MEM_MAP]
QED

(* The invariant's own clauses after the flip: all of ao_place_inv but the ids,
   the SSA form and the places. *)
Theorem ao_cmp_flip_inv_clauses:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM i (fn_insts f0) /\ ~MEM i.inst_id (MAP (SND o SND) rest) /\
  DISJOINT (set i.inst_outputs) flipped /\
  set out SUBSET set (fn_insts g) /\
  (!u. MEM u out /\ is_comparator u.inst_opcode ==> u.inst_id = i.inst_id) /\
  ao_cmp_flip_scan (dfg_build_function g) out = (flips,removes,inserts) /\
  flipped' = flipped UNION ao_cmp_flipped (dfg_build_function g) out flips /\
  ao_cmp_flip_function_supply (dfg_build_function g) supply out g =
    (g',supply') ==>
  ao_fold_shape f0 s0 (truthy UNION flipped') rest g' supply' /\
  (!x. x IN flipped' ==>
     ?j. MEM j (fn_insts f0) /\ MEM x j.inst_outputs /\
         ~MEM j.inst_id (MAP (SND o SND) rest)) /\
  (!j x. MEM j (fn_insts g') /\ j.inst_opcode = ISZERO /\
         MEM j.inst_id (MAP (\j. j.inst_id) (fn_insts f0)) /\
         MEM (Var x) j.inst_operands ==> x NOTIN flipped')
Proof
  strip_tac >>
  `!x. x IN ao_cmp_flipped (dfg_build_function g) out flips ==> MEM x i.inst_outputs` by
    (rpt strip_tac >> drule ao_cmp_flipped_source >> strip_tac >>
     qpat_assum `ao_cmp_source _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [algebraicOptCmpScanProofsTheory.ao_cmp_source_def]) >>
     drule_all ao_place_inv_outputs >> strip_tac >>
     `MEM inst (fn_insts g)` by fs[SUBSET_DEF] >>
     `inst.inst_id = i.inst_id` by metis_tac[] >>
     qpat_assum `ao_place_inv _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
     `inst = j` by metis_tac[fn_insts_id_unique] >> fs[]) >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `!x. x IN flipped' ==> ?j. MEM j (fn_insts f0) /\ MEM x j.inst_outputs /\
      ~MEM j.inst_id (MAP (SND o SND) rest)` by
    (gen_tac >> simp[IN_UNION] >> strip_tac >> res_tac >> metis_tac[]) >>
  Cases_on `flips = []`
  >- (qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
      simp[ao_cmp_flip_function_supply_def] >> strip_tac >>
      gvs[ao_cmp_flipped_def, ao_fold_shape_def] >> rpt conj_tac >> first_assum ACCEPT_TAC) >>
  Cases_on `ao_name_inserts_supply supply inserts` >>
  rename1 `ao_name_inserts_supply supply inserts = (named,next)` >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def, NULL_EQ] >> strip_tac >>
  `!j. MEM j (fn_insts g') ==> ?u. MEM u (fn_insts g) /\
     MEM j (ao_cmp_flip_apply_inst flips removes named u)` by
    (qpat_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (fn th => ONCE_REWRITE_TAC [GSYM th]) >>
     simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS, CONJ_COMM]) >>
  suspend "clauses"
QED
Resume ao_cmp_flip_inv_clauses[clauses]:
  `ALL_DISTINCT (MAP (\u. u.inst_id) (fn_insts g))` by
    fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
  `ao_cmp_flipped (dfg_build_function g) out flips SUBSET
    ao_cmp_flipped (dfg_build_function g) (fn_insts g) flips` by
    (fs[SUBSET_DEF, ao_cmp_flipped_def] >> metis_tac[]) >>
  `!u opc w op. MEM u (fn_insts g) /\ ALOOKUP flips u.inst_id = SOME (opc,w,op) ==>
    is_comparator u.inst_opcode /\ is_comparator opc /\ ?v. u.inst_operands = [op; Lit v]` by
    (rpt strip_tac >> drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
     drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `MEM inst (fn_insts g)` by fs[SUBSET_DEF] >>
     `inst = u` by metis_tac[fn_insts_id_unique] >> metis_tac[]) >>
  `!u v id z. MEM u (fn_insts g) /\ ALOOKUP named u.inst_id = SOME (v,id,z) ==>
    u.inst_opcode = ASSERT /\
    ao_cmp_flip_apply_inst flips removes named u =
      [<|inst_id := id; inst_opcode := ISZERO; inst_operands := [Var v];
         inst_outputs := [z]; inst_error_msg := NONE; inst_alloc_pin := NONE|>;
       u with inst_operands := [Var z]]` by
    (rpt strip_tac >> drule_all ao_cmp_insert_apply >> simp[]) >>
  conj_tac >- suspend "shape" >>
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j. MEM j (fn_insts g') ==> _` drule >> strip_tac >>
  Cases_on `ALOOKUP named u.inst_id`
  >- suspend "old_iszero" >>
  rename1 `ALOOKUP named u.inst_id = SOME info` >> PairCases_on `info` >>
  drule_all ao_cmp_insert_apply >> strip_tac >>
  fs[MEM_MAP] >>
  drule_all algebraicOptSupplyProofsTheory.ao_name_inserts_supply_lookup_bound >>
  drule algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound >>
  fs[EVERY_MEM] >> metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS, prim_recTheory.LESS_REFL]
QED
Resume ao_cmp_flip_inv_clauses[old_iszero]:
  Cases_on `ALOOKUP flips u.inst_id`
  >- (Cases_on `MEM u.inst_id removes` >> fs[ao_cmp_flip_apply_inst_def] >>
      drule_all ao_cmp_untouched_reads >>
      simp[DISJOINT_ALT, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
  rename1 `ALOOKUP flips u.inst_id = SOME action` >> PairCases_on `action` >>
  qpat_assum `!u opc w op. MEM u (fn_insts g) /\ ALOOKUP flips u.inst_id = _ ==> _` drule_all >>
  fs[ao_cmp_flip_apply_inst_def, is_comparator_def]
QED
Resume ao_cmp_flip_inv_clauses[shape]:
  `fn_entry_label g' = fn_entry_label g` by
    (qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (SUBST_ALL_TAC o SYM) >>
     Cases_on `g.fn_blocks` >> fs[fn_entry_label_def, entry_block_def, ao_cmp_flip_apply_fn_def]) >>
  `ao_cmp_flip_function_supply (dfg_build_function g) supply out g = (g',supply')` by
    simp[ao_cmp_flip_function_supply_def, NULL_EQ] >>
  drule_all ao_cmp_flip_function_supply_covers >> strip_tac >>
  simp_tac bool_ss [ao_fold_shape_def] >> asm_simp_tac bool_ss [] >>
  rpt conj_tac
  >- first_assum ACCEPT_TAC
  >- (fs[ir_supply_extends_def, ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
      metis_tac[arithmeticTheory.LESS_LESS_EQ_TRANS])
  >- (qexists_tac `visited` >> simp[])
  >- (qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (SUBST_ALL_TAC o SYM) >>
      simp[ao_cmp_flip_apply_fn_def, LIST_REL_MAP2])
  >- suspend "iszeros" >>
  suspend "readers"
QED
Resume ao_cmp_flip_inv_clauses[iszeros]:
  gen_tac >> strip_tac >>
  qpat_assum `!u. MEM u (fn_insts f0) /\ u.inst_opcode = ISZERO ==> _` drule_all >>
  strip_tac >> rename1 `MEM keep (fn_insts g)` >>
  `~is_comparator keep.inst_opcode /\ keep.inst_opcode <> ASSERT` by fs[is_comparator_def] >>
  `ALOOKUP flips keep.inst_id = NONE` by
    (Cases_on `ALOOKUP flips keep.inst_id` >> simp[] >> rename1 `ALOOKUP flips keep.inst_id = SOME a` >>
     PairCases_on `a` >> qpat_assum `!u opc w op. MEM u (fn_insts g) /\ ALOOKUP flips u.inst_id = _ ==> _` drule_all >> simp[]) >>
  `ALOOKUP named keep.inst_id = NONE` by
    (Cases_on `ALOOKUP named keep.inst_id` >> simp[] >> rename1 `ALOOKUP named keep.inst_id = SOME a` >>
     PairCases_on `a` >> drule_all ao_cmp_insert_apply >> simp[]) >>
  `DISJOINT (set keep.inst_outputs) (ao_cmp_flipped (dfg_build_function g) out flips)` by
    (drule_all (Q.INST [`xs` |-> `fn_insts g`, `dfg` |-> `dfg_build_function g`]
       ao_cmp_flipped_noncomparator_writes |> REWRITE_RULE [GSYM ssa_form_def]) >>
     fs[DISJOINT_ALT, SUBSET_DEF] >> metis_tac[]) >>
  qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (SUBST_ALL_TAC o SYM) >>
  qexists_tac `HD (ao_cmp_flip_apply_inst flips removes named keep)` >>
  simp[algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_fn_insts, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
  qexists_tac `keep` >>
  Cases_on `MEM keep.inst_id removes` >> gvs[ao_cmp_flip_apply_inst_def, DISJOINT_UNION, DISJOINT_SYM]
QED
Resume ao_cmp_flip_inv_clauses[readers]:
  rpt gen_tac >> strip_tac >>
  qpat_assum `!j. MEM j (fn_insts g') ==> _` drule >> strip_tac >>
  `MEM (Var v) u.inst_operands ==> is_truthy_inst u.inst_opcode \/ u.inst_opcode = ASSIGN` by
    (fs[IN_UNION, SUBSET_DEF] >> strip_tac >>
     `v IN truthy \/ v IN flipped \/ v IN ao_cmp_flipped (dfg_build_function g) (fn_insts g) flips` by metis_tac[] >>
     fs[is_truthy_inst_def] >>
     metis_tac[REWRITE_RULE [MEM_operand_vars_eq_Var] ao_cmp_flipped_read_opcode]) >>
  Cases_on `ALOOKUP named u.inst_id` >- suspend "old_reader" >>
  rename1 `ALOOKUP named u.inst_id = SOME info` >> PairCases_on `info` >>
  drule_all ao_cmp_insert_apply >> strip_tac >> fs[is_truthy_inst_def]
QED
Resume ao_cmp_flip_inv_clauses[old_reader]:
  Cases_on `ALOOKUP flips u.inst_id`
  >- (Cases_on `MEM u.inst_id removes` >> gvs[ao_cmp_flip_apply_inst_def] >> metis_tac[]) >>
  rename1 `ALOOKUP flips u.inst_id = SOME action` >> PairCases_on `action` >>
  qpat_assum `!u opc w op. MEM u (fn_insts g) /\ ALOOKUP flips u.inst_id = _ ==> _`
    drule_all >> strip_tac >>
  qpat_x_assum `MEM i' (ao_cmp_flip_apply_inst flips removes named u)`
    mp_tac >> asm_simp_tac (srw_ss()) [ao_cmp_flip_apply_inst_def] >>
  disch_then SUBST_ALL_TAC >>
  `MEM (Var v) u.inst_operands` by fs[] >>
  qpat_x_assum `MEM (Var v) u.inst_operands ==> _` drule >>
  fs[is_comparator_def, is_truthy_inst_def]
QED
Finalise ao_cmp_flip_inv_clauses

(* The inserted ISZERO and the ASSERT that reads it. *)
Theorem ao_cmp_inserted_wf:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  ir_supply_inst_ok supply /\
  MEM inst (fn_insts fn) /\ inst_wf inst /\
  ALOOKUP named inst.inst_id = SOME (out,id,v) ==>
  EVERY inst_wf (ao_cmp_flip_apply_inst flips removes named inst)
Proof
  strip_tac >> drule_all ao_cmp_insert_apply >> strip_tac >> simp[] >>
  fs[inst_wf_def]
QED

(* The availability clause of ao_place through the flip, for any chunk of
   fn. *)
Theorem ao_cmp_applied_available:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  ir_supply_inst_ok supply /\
  set chunk SUBSET set (fn_insts fn) /\
  applied = FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk) /\
  (!m. m < LENGTH chunk ==>
     if (EL m chunk).inst_opcode = PHI then
       phi_edge_uses_wf f0 bb (EL m chunk)
     else
       !v. MEM (Var v) (EL m chunk).inst_operands ==>
         def_available_at f0 bb (SOME i) v \/
         ?h. h < m /\ MEM v (EL h chunk).inst_outputs) ==>
  !m. m < LENGTH applied ==>
    if (EL m applied).inst_opcode = PHI then
      phi_edge_uses_wf f0 bb (EL m applied)
    else
      !v. MEM (Var v) (EL m applied).inst_operands ==>
        def_available_at f0 bb (SOME i) v \/
        ?h. h < m /\ MEM v (EL h applied).inst_outputs
Proof
  strip_tac >> rpt gen_tac >> strip_tac >>
  qabbrev_tac `emit = ao_cmp_flip_apply_inst flips removes named` >>
  `?pre src post k. chunk = pre ++ src::post /\ k < LENGTH (emit src) /\
    m = LENGTH (FLAT (MAP emit pre)) + k` by
    (qpat_x_assum `m < LENGTH applied` mp_tac >> asm_simp_tac bool_ss [] >>
     rpt (pop_assum kall_tac) >> qid_spec_tac `m` >> Induct_on `chunk` >> simp[] >>
     rpt strip_tac >> Cases_on `m < LENGTH (emit h)`
     >- (qexistsl_tac [`[]`, `h`, `chunk`, `m`] >> simp[]) >>
     first_x_assum (qspec_then `m - LENGTH (emit h)` mp_tac) >> impl_tac >- decide_tac >>
     strip_tac >> qexistsl_tac [`h::pre`, `src`, `post`, `k`] >> simp[] >> decide_tac) >>
  qabbrev_tac `prefix = FLAT (MAP emit pre)` >>
  `MEM src (fn_insts fn) /\ LENGTH pre < LENGTH chunk /\ EL (LENGTH pre) chunk = src` by
    (fs[SUBSET_DEF, MEM_APPEND, EL_APPEND_EQN] >> metis_tac[]) >>
  `EL m applied = EL k (emit src)` by fs[Abbr `prefix`, MAP_APPEND, EL_APPEND_EQN] >>
  `(!opc w op. ALOOKUP flips src.inst_id = SOME (opc,w,op) ==>
       is_comparator src.inst_opcode /\ is_comparator opc) /\
    (MEM src.inst_id removes ==> src.inst_opcode = ISZERO) /\
    (!out id v. ALOOKUP named src.inst_id = SOME (out,id,v) ==> src.inst_opcode = ASSERT)` by
    (`fn_inst_ids_distinct fn` by simp[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
     drule_all ao_cmp_flip_scan_lookup_safety >>
     disch_then (fn th => mp_tac (Q.SPEC `src` (cj 1 th)) >>
                          mp_tac (Q.SPEC `src` (cj 2 th))) >>
     simp[] >> rpt strip_tac >> drule_all ao_cmp_insert_apply >> simp[]) >>
  qpat_x_assum `!m. m < LENGTH chunk ==> _` (qspec_then `LENGTH pre` mp_tac) >> asm_simp_tac bool_ss [] >>
  Cases_on `src.inst_opcode = PHI`
  >- (`emit src = [src]` by
        (simp[Abbr `emit`, ao_cmp_flip_apply_inst_def] >> rpt CASE_TAC >> gvs[is_comparator_def]) >>
      fs[]) >>
  `(EL k (emit src)).inst_opcode <> PHI` by
    (mp_tac (Q.INST [`inst` |-> `src`] ao_cmp_flip_apply_inst_structure) >>
     asm_simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (emit = ao_cmp_flip_apply_inst flips removes named)``))] >>
     simp[EVERY_MEM] >> metis_tac[EL_MEM]) >>
  asm_simp_tac bool_ss [] >> rpt strip_tac >>
  `MEM (Var v) src.inst_operands \/ ?h. h < k /\ MEM v (EL h (emit src)).inst_outputs` by
    (irule (REWRITE_RULE [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
       (ASSUME ``Abbrev (emit = ao_cmp_flip_apply_inst flips removes named)``))] ao_cmp_chunk_use) >>
     metis_tac[]) >~ [`MEM v (EL h (emit src)).inst_outputs`] >-
    (rename1 `MEM v (EL h (emit src)).inst_outputs` >> disj2_tac >> qexists_tac `LENGTH prefix + h` >>
     fs[Abbr `prefix`, MAP_APPEND, EL_APPEND_EQN] >>
     `h < LENGTH (emit src)` by decide_tac >> simp[]) >>
  qpat_assum `!v. MEM (Var v) src.inst_operands ==> _` drule >> strip_tac >- simp[] >>
  `?j. MEM j prefix /\ MEM v j.inst_outputs` by
    (simp[Abbr `prefix`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     `MEM v (FLAT (MAP (\j. j.inst_outputs) (emit (EL h pre))))` suffices_by
       (simp[MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[EL_MEM]) >>
     gvs[Abbr `emit`, algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_inst_outputs, MEM_APPEND, EL_APPEND_EQN]) >>
  qpat_x_assum `MEM j prefix` (strip_assume_tac o REWRITE_RULE [MEM_EL]) >>
  disj2_tac >> qexists_tac `n` >> conj_tac >- decide_tac >>
  PURE_REWRITE_TAC[MAP_APPEND, FLAT_APPEND] >> fs[Abbr `prefix`, EL_APPEND_EQN]
QED

(* A chunk of fn against the chunk the flip makes of it, run from two states.
   The chunk is any, so changed and kept instructions may stand in it in any
   number. *)
Theorem ao_cmp_applied_chunk:
  ALL_DISTINCT (MAP (\i. i.inst_id) (fn_insts fn)) /\
  ALL_DISTINCT (FLAT (MAP (\i. i.inst_outputs) (fn_insts fn))) /\
  set insts SUBSET set (fn_insts fn) /\
  ao_cmp_flip_scan (dfg_build_function fn) insts = (flips,removes,inserts) /\
  ao_name_inserts_supply supply inserts = (named,supply') /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  ignored = set supply'.irs_used_vars DIFF set supply.irs_used_vars /\
  changed = ao_cmp_flipped (dfg_build_function fn) insts flips /\
  set chunk SUBSET set (fn_insts fn) /\ EVERY inst_wf chunk /\
  ao_cmp_state_rel ignored changed s t /\
  s.vs_current_bb = t.vs_current_bb /\ s.vs_prev_bb = t.vs_prev_bb ==>
  (?e. ao_cmp_exec_chunk k ctx chunk s = Error e) \/
  lift_result
    (\u v. ao_cmp_state_rel ignored changed u v /\
           u.vs_current_bb = v.vs_current_bb /\ u.vs_prev_bb = v.vs_prev_bb)
    (execution_equiv UNIV) (execution_equiv UNIV)
    (ao_cmp_exec_chunk k ctx chunk s)
    (ao_cmp_exec_chunk k ctx
       (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk)) t)
Proof
  map_every qid_spec_tac [`t`, `s`] >> Induct_on `chunk`
  >- (simp[ao_cmp_exec_chunk_def, lift_result_def] >> metis_tac[]) >>
  simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >> strip_tac >>
  `(h.inst_opcode = ISZERO \/ h.inst_opcode = ASSERT) ==> LENGTH h.inst_operands = 1` by
    metis_tac[ao_inst_wf_unary] >>
  mp_tac (Q.SPECL [`fn`,`flips`,`removes`,`inserts`,`supply`,`named`,`supply'`,
    `h`,`ignored`,`changed`,`k`,`ctx`,`s`,`t`,`insts`] ao_cmp_instruction_boundary) >>
  asm_simp_tac bool_ss [] >> impl_tac >- first_assum ACCEPT_TAC >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac)
  >- simp[] >>
  Cases_on `is_terminator h.inst_opcode`
  >- (`ao_cmp_flip_apply_inst flips removes named h = [h]` by
        (irule ao_cmp_untouched_apply >>
         mp_tac (Q.SPECL [`fn`,`flips`,`removes`,`inserts`,`supply`,`named`,`supply'`,`h`,`insts`]
           ao_cmp_selected_chunk_shape) >> asm_simp_tac bool_ss [] >> metis_tac[]) >>
      fs[] >> simp[ao_cmp_exec_chunk_def] >>
      Cases_on `step_inst k ctx h s` >> Cases_on `step_inst k ctx h t` >>
      fs[lift_result_def] >>
      first_x_assum (qspecl_then [`v with vs_inst_idx := SUC s.vs_inst_idx`,
                                `v' with vs_inst_idx := SUC t.vs_inst_idx`] mp_tac) >>
      simp[ao_cmp_state_rel_indices]) >>
  simp[ao_cmp_exec_chunk_append] >>
  Cases_on `step_inst k ctx h s` >>
  Cases_on `ao_cmp_exec_chunk k ctx (ao_cmp_flip_apply_inst flips removes named h) t` >>
  fs[lift_result_def] >>
  first_x_assum (qspecl_then [`v with vs_inst_idx := SUC s.vs_inst_idx`,`v'`] mp_tac) >>
  mp_tac (Q.SPECL [`ignored`,`changed`,`v`,`v'`,`SUC s.vs_inst_idx`,`v'.vs_inst_idx`]
    ao_cmp_state_rel_indices) >> simp[]
QED

(* A comparator the transform emits is all it emits. *)
Theorem ao_transform_inst_comparator_singleton:
  is_comparator inst.inst_opcode /\
  MEM u (ao_transform_inst dfg ra lbl idx targets fr inst) /\
  is_comparator u.inst_opcode ==>
  ao_transform_inst dfg ra lbl idx targets fr inst = [u]
Proof
  strip_tac >> qabbrev_tac `r = ao_resolve_iszero_inst targets inst` >>
  `is_comparator r.inst_opcode` by simp[Abbr `r`, ao_resolve_iszero_inst_fields] >>
  qpat_x_assum `MEM u _` mp_tac >> simp_tac bool_ss [ao_transform_inst_def, LET_THM] >>
  qpat_assum `Abbrev (r = _)` (PURE_REWRITE_TAC o single o GSYM o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  Cases_on `r.inst_outputs = []` >- simp[] >>
  `r.inst_opcode <> ASSIGN /\ r.inst_opcode <> PHI /\ r.inst_opcode <> PARAM` by fs[is_comparator_def] >>
  asm_simp_tac bool_ss [] >> Cases_on `ao_opt_producer dfg r` >> simp[]
  >- (qabbrev_tac `p = ao_pre_flip_inst r` >>
      `ao_peephole_inst dfg ra lbl idx fr p = ao_opt_comparator dfg ra lbl idx fr p` by
        (`is_comparator p.inst_opcode /\ p.inst_outputs <> []` by simp[Abbr `p`, ao_pre_flip_inst_shape] >>
         fs[is_comparator_def] >> simp[ao_peephole_inst_def]) >>
      asm_simp_tac bool_ss [] >>
      Cases_on `p.inst_operands` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `t` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `t'` >> simp[ao_opt_comparator_def, ao_post_flip_result_def] >>
      Cases_on `h = h'` >> simp[] >>
      Cases_on `ao_opt_cmp_range ra lbl idx p (p.inst_opcode = GT \/ p.inst_opcode = SGT)
        (p.inst_opcode = SGT \/ p.inst_opcode = SLT)` >> simp[ao_post_flip_result_def] >>
      pairarg_tac >> simp[] >> rpt (IF_CASES_TAC >> simp[ao_post_flip_result_def]) >>
      Cases_on `fr "not"` >> Cases_on `fr "xor"` >> Cases_on `fr "iz"` >>
      simp[ao_cmp_prefer_iz_zero_def, ao_cmp_prefer_iz_max_def,
           ao_cmp_prefer_iz_general_def, ao_post_flip_result_def] >>
      rpt strip_tac >> gvs[ao_post_flip_inst_shape, is_comparator_def]) >>
  drule ao_opt_producer_shape >> strip_tac >> simp[ao_post_flip_result_def]
QED

(* The transformed comparator's own chunk across the flip. *)
Theorem ao_cmp_flip_own_place:
  ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb i out /\
  DISJOINT (set i.inst_outputs) flipped /\
  set out SUBSET set (fn_insts g) /\
  (!u. MEM u out /\ is_comparator u.inst_opcode ==>
       u.inst_id = i.inst_id /\ out = [u]) /\
  ao_cmp_flip_scan (dfg_build_function g) out = (flips,removes,inserts) /\
  ~NULL flips /\
  flipped' = flipped UNION ao_cmp_flipped (dfg_build_function g) out flips ==>
  ao_place ctx f0 s0 (ao_value_rel truthy flipped') bb i
    (FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) out))
Proof
  strip_tac >>
  `?u opc w' op. out = [u] /\ ALOOKUP flips u.inst_id = SOME (opc,w',op)` by
    (Cases_on `flips` >> fs[] >> PairCases_on `h` >>
     mp_tac (Q.SPECL [`dfg_build_function g`, `out`, `(h0,h1,h2,h3)::t`, `removes`, `inserts`, `h0`, `h1`, `h2`, `h3`]
       algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin) >>
     asm_simp_tac (srw_ss()) [] >> metis_tac[]) >>
  `ALL_DISTINCT (MAP (\j. j.inst_id) out) /\ MEM u out` by simp[] >>
  drule_all ao_cmp_producer_apply >> disch_then (qspec_then `named` strip_assume_tac) >>
  drule algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_origin >>
  disch_then (REPEAT_TCL CHOOSE_THEN (map_every assume_tac o CONJUNCTS)) >>
  `i.inst_outputs = [v] /\ i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\ u.inst_opcode <> PHI` by
    (qpat_assum `ao_place _ _ _ _ _ _ _`
       (mp_tac o REWRITE_RULE [ASSUME ``out = [u:instruction]``, ao_place_def]) >>
     qpat_assum `is_comparator u.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
     asm_simp_tac (srw_ss()) [is_terminator_def]) >>
  `ao_cmp_flipped (dfg_build_function g) out flips = {v}` by
    (simp[EXTENSION, ao_cmp_flipped_def] >> metis_tac[alistTheory.ALOOKUP_MEM]) >>
  `op <> Var v` by
    (strip_tac >> `MEM u (fn_insts g) /\ MEM v (operand_vars u.inst_operands)` by fs[SUBSET_DEF, MEM_operand_vars_eq_Var] >>
     drule_all dfg_build_function_uses_complete >> strip_tac >>
     gvs[is_comparator_def]) >>
  qpat_x_assum `ao_place _ _ _ _ _ _ _`
    (map_every assume_tac o CONJUNCTS o REWRITE_RULE [ASSUME ``out = [u:instruction]``, ao_place_def]) >>
  qabbrev_tac `emit = u with <|inst_opcode := opc; inst_operands := [op; Lit w']|>` >>
  `emit.inst_opcode = opc /\ emit.inst_operands = [op; Lit w'] /\
   emit.inst_id = u.inst_id /\ emit.inst_outputs = [v]` by simp[Abbr `emit`] >>
  `inst_wf emit /\ emit.inst_opcode <> PHI /\ ~is_terminator emit.inst_opcode /\
   emit.inst_opcode <> ADDRESS /\ emit.inst_opcode <> SIGNEXTEND` by
    (qpat_assum `is_comparator u.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
     asm_simp_tac (srw_ss()) [inst_wf_def, is_terminator_def, passSharedDefsTheory.flip_comparison_opcode_def]) >>
  qpat_assum `!m. m < LENGTH [u] ==> _`
    (qspec_then `0` (assume_tac o SIMP_RULE (srw_ss())
       [ASSUME ``u.inst_opcode <> PHI``, ASSUME ``u.inst_operands = [op; Lit w]``])) >>
  asm_simp_tac (srw_ss()) [Once ao_place_def] >> conj_tac >- metis_tac[] >>
  rpt strip_tac >>
  `!x. Var x = op /\ MEM x (fn_ir_vars f0) ==>
        ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)` by
    (rpt strip_tac >> `x <> v` by metis_tac[] >>
     qpat_x_assum `!x. Var x = op /\ _ ==> _` (qspec_then `x` mp_tac) >>
     asm_simp_tac (srw_ss()) [ao_value_rel_def]) >>
  qpat_x_assum `!n k s t. lookup_block _ _ = _ /\ _ ==> _`
    (qspecl_then [`n`,`k`,`s`,`t`] mp_tac) >>
  asm_simp_tac (srw_ss()) [] >> strip_tac >>
  namedCases_on `eval_operand op t` ["", "input"]
  >- (`step_inst k ctx u t = Error "undefined operand"` by
        (qpat_assum `is_comparator u.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
         simp[step_inst_non_invoke] >> PURE_ASM_REWRITE_TAC[step_inst_base_def] >>
         simp[exec_pure2_def, eval_operand_def]) >>
      Cases_on `step_inst k ctx i s` >> fs[ao_cmp_exec_chunk_single, lift_result_def]) >>
  `?b. step_inst k ctx u t = OK (update_var v (bool_to_word b) t) /\
       step_inst k ctx emit t = OK (update_var v (bool_to_word (~b)) t)` by
    (mp_tac (Q.SPECL [`k`,`ctx`,`u`,`op`,`v`,`t`,`t`,`input`,`w`,
       `u.inst_opcode = SGT \/ u.inst_opcode = SLT`, `u.inst_opcode = GT \/ u.inst_opcode = SGT`,
       `lo`,`never`,`hi`] algebraicOptCmpLocalProofsTheory.ao_cmp_producer_refresh) >>
     qpat_assum `is_comparator u.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
     asm_simp_tac (srw_ss()) [Abbr `emit`]) >>
  Cases_on `step_inst k ctx i s` >> fs[ao_cmp_exec_chunk_single, lift_result_def] >>
  Cases_on `b` >> gvs[ao_same_frame_def, state_equiv_def, execution_equiv_def, ao_value_rel_def, ao_main_lookup_def,
      bool_to_word_def, lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  metis_tac[]
QED

Theorem ao_cmp_flip_place_inv:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  MEM i (fn_insts f0) /\ ~MEM i.inst_id (MAP (SND o SND) rest) /\
  DISJOINT (set i.inst_outputs) flipped /\
  set out SUBSET set (fn_insts g) /\
  (!u. MEM u out /\ is_comparator u.inst_opcode ==>
       u.inst_id = i.inst_id /\ out = [u]) /\
  (?bb b chunks.
       MEM (bb,b) (ZIP (f0.fn_blocks,g.fn_blocks)) /\
       b.bb_instructions = FLAT chunks /\
       LIST_REL (\src c.
         ao_place ctx f0 s0 (ao_value_rel truthy flipped) bb src c /\
         (MEM src.inst_id (MAP (SND o SND) rest) ==>
            ao_waiting f0 (truthy UNION flipped) src c))
         bb.bb_instructions chunks /\
       MEM (i,out) (ZIP (bb.bb_instructions,chunks))) /\
  ao_cmp_flip_scan (dfg_build_function g) out = (flips,removes,inserts) /\
  flipped' = flipped UNION ao_cmp_flipped (dfg_build_function g) out flips /\
  ao_cmp_flip_function_supply (dfg_build_function g) supply out g =
    (g',supply') ==>
  ao_place_inv ctx f0 s0 truthy flipped' rest g' supply'
Proof
  strip_tac >>
  `!u. MEM u out /\ is_comparator u.inst_opcode ==> u.inst_id = i.inst_id` by metis_tac[] >>
  drule_all ao_cmp_flip_inv_clauses >> strip_tac >>
  drule_all ao_place_inv_wf >> strip_tac >>
  `ir_supply_inst_ok supply /\ ir_supply_covers_fn supply g /\
   ir_supply_covers_fn supply f0 /\ fn_inst_ids_distinct g /\ ssa_form g` by
    fs[ao_place_inv_def, ao_fold_shape_def] >>
  `fn_inst_ids_distinct g'` by
    metis_tac[ao_cmp_flip_function_supply_well_formed,
      algebraicOptSupplyProofsTheory.ao_initial_inst_id_bound, wf_function_def] >>
  `ssa_form g'` by
    (irule algebraicOptSsaCmpProofsTheory.ao_cmp_flip_function_supply_ssa >>
     qexistsl_tac [`dfg_build_function g`,`g`,`out`,`supply`,`supply'`] >>
     simp[GSYM algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt,
          SUBSET_DEF, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_member,
        unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  `fn_entry_label f0 = SOME s0.vs_current_bb` by fs[ao_place_inv_def] >>
  rewrite_tac[Once ao_place_inv_def] >> rpt conj_tac >>
  TRY (first_assum ACCEPT_TAC) >>
  Cases_on `NULL flips`
  >- gvs[ao_cmp_flip_function_supply_def, NULL_EQ, ao_cmp_flipped_def,
          ao_place_inv_def] >>
  Cases_on `ao_name_inserts_supply supply inserts` >>
  rename1 `ao_name_inserts_supply supply inserts = (named,next)` >>
  qpat_x_assum `ao_cmp_flip_function_supply _ _ _ _ = _` mp_tac >>
  simp[ao_cmp_flip_function_supply_def] >> strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def]) >>
  qpat_x_assum `ao_cmp_flip_apply_fn _ _ _ _ = g'` (SUBST1_TAC o SYM) >>
  simp[ao_cmp_flip_apply_fn_def, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> rename1 `MEM (src,dst) (ZIP (f0.fn_blocks,g.fn_blocks)) /\ _ ==> _` >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac (Q.X_CHOOSE_THEN `candidate` strip_assume_tac)) >>
  `src = bb ==> dst = b` by
    (imp_res_tac LIST_REL_LENGTH >>
     `ALL_DISTINCT (MAP FST (ZIP (f0.fn_blocks,g.fn_blocks)))` by
       (simp[MAP_ZIP] >> metis_tac[wf_function_def, fn_labels_def, ALL_DISTINCT_MAP]) >>
     metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM, optionTheory.SOME_11]) >>
  qabbrev_tac `parts = if src = bb then chunks' else candidate` >>
  `dst.bb_instructions = FLAT parts /\ LIST_REL (\j c. ao_place ctx f0 s0 (ao_value_rel truthy flipped) src j c /\
      (MEM j.inst_id (MAP (SND o SND) rest) ==> ao_waiting f0 (truthy UNION flipped) j c))
      src.bb_instructions parts` by (Cases_on `src = bb` >> fs[Abbr `parts`]) >>
  `MEM src f0.fn_blocks /\ MEM dst g.fn_blocks` by
    metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  qexists_tac `MAP (\chunk. FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk)) parts` >>
  simp[MAP_FLAT, rich_listTheory.FLAT_FLAT, MAP_MAP_o, combinTheory.o_DEF, LIST_REL_MAP2] >>
  irule LIST_REL_MEM_MONO >> goal_assum (drule_at Any) >>
  Cases >> rename1 `MEM (source,chunk) (ZIP (src.bb_instructions,parts))` >>
  simp[] >> strip_tac >>
  `MEM source src.bb_instructions /\ MEM chunk parts` by
    metis_tac[LIST_REL_LENGTH, MEM_ZIP_MEM_MAP, pairTheory.FST, pairTheory.SND] >>
  `!u. MEM u chunk ==> MEM u (fn_insts g)` by
    metis_tac[MEM_FLAT, MEM_fn_insts] >>
  `ALL_DISTINCT (MAP (\u. u.inst_id) (fn_insts g))` by
    fs[algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt] >>
  drule_all ao_cmp_flip_scan_lookup_safety >> strip_tac >>
  `!u. MEM u (fn_insts g) /\ ~is_comparator u.inst_opcode ==>
       ALOOKUP flips u.inst_id = NONE` by
    (rpt strip_tac >> Cases_on `ALOOKUP flips u.inst_id` >> simp[] >>
     rename1 `ALOOKUP flips u.inst_id = SOME info` >> PairCases_on `info` >>
     first_x_assum drule_all >> simp[]) >>
  reverse conj_tac >- suspend "waiting" >>
  suspend "place"
QED
Resume ao_cmp_flip_place_inv[waiting]:
  strip_tac >>
  qpat_x_assum `_ ==> ao_waiting _ _ _ _` mp_tac >>
  asm_simp_tac bool_ss [combinTheory.o_DEF] >>
  REVERSE (disch_then (strip_assume_tac o REWRITE_RULE [ao_waiting_def]))
  >- suspend "waiting_assert"
  >- suspend "waiting_copy" >>
  suspend "waiting_single"
QED
Resume ao_cmp_flip_place_inv[waiting_assert]:
  rename1 `iz.inst_outputs = [temp]` >> rename1 `iz.inst_opcode = ISZERO` >>
  qabbrev_tac `a = source with inst_operands := [Var temp]` >>
  `MEM iz (fn_insts g) /\ MEM a (fn_insts g) /\ a.inst_opcode = ASSERT /\
   a.inst_operands = [Var temp]` by
    (fs[Abbr `a`] >> metis_tac[MEM]) >>
  `MEM a (dfg_get_uses (dfg_build_function g) temp)` by
    (irule dfg_build_function_uses_complete >> simp[MEM_operand_vars_eq_Var]) >>
  `~MEM iz.inst_id removes` by
    (strip_tac >> drule_all ao_cmp_remove_lookup_cert >>
     simp[LENGTH_EQ_1] >> metis_tac[MEM, HD]) >>
  `ALOOKUP named iz.inst_id = NONE` by
    (Cases_on `ALOOKUP named iz.inst_id` >> simp[] >>
     rename1 `ALOOKUP named iz.inst_id = SOME info` >> PairCases_on `info` >>
     drule_all ao_cmp_insert_apply >> simp[]) >>
  `ALOOKUP named a.inst_id = NONE` by
    (Cases_on `ALOOKUP named a.inst_id` >> simp[] >>
     rename1 `ALOOKUP named a.inst_id = SOME info` >> PairCases_on `info` >>
     `LENGTH a.inst_operands = 1` by simp[] >>
     drule_all ao_cmp_named_shape >> strip_tac >>
     `temp IN flipped'` by (fs[] >> metis_tac[]) >>
     qpat_assum `!x. x IN flipped' ==> _` drule >> strip_tac >>
     fs[fn_ir_vars_member, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  `~MEM a.inst_id removes` by
    (strip_tac >> qpat_assum `!i. MEM i _ /\ MEM i.inst_id removes ==> _`
       drule_all >> simp[]) >>
  `ALOOKUP flips iz.inst_id = NONE /\ ALOOKUP flips a.inst_id = NONE` by
    (conj_tac >> qpat_assum `!u. MEM u _ /\ ~is_comparator u.inst_opcode ==> _` irule >>
     simp[is_comparator_def]) >>
  asm_simp_tac (srw_ss()) [ao_cmp_flip_apply_inst_def, ao_waiting_def] >>
  metis_tac[IN_UNION]
QED
Resume ao_cmp_flip_place_inv[waiting_copy]:
  qabbrev_tac `a = source with inst_opcode := ASSIGN` >>
  `MEM a (fn_insts g) /\ a.inst_opcode = ASSIGN` by
    (simp[Abbr `a`] >> metis_tac[MEM]) >>
  `ALOOKUP named a.inst_id = NONE` by
    (Cases_on `ALOOKUP named a.inst_id` >> simp[] >>
     rename1 `ALOOKUP named a.inst_id = SOME info` >> PairCases_on `info` >>
     drule_all ao_cmp_insert_apply >> simp[]) >>
  `ALOOKUP flips a.inst_id = NONE /\ ~MEM a.inst_id removes` by
    (qpat_assum `!u. MEM u _ /\ ~is_comparator u.inst_opcode ==> _` (qspec_then `a` mp_tac) >>
     qpat_assum `!u. MEM u _ /\ MEM u.inst_id removes ==> _` (qspec_then `a` mp_tac) >>
     simp[is_comparator_def]) >>
  asm_simp_tac (srw_ss()) [ao_cmp_flip_apply_inst_def, ao_waiting_def] >>
  metis_tac[IN_UNION]
QED
Resume ao_cmp_flip_place_inv[waiting_single]:
  `MEM source (fn_insts g)` by metis_tac[MEM] >>
  `ALOOKUP flips source.inst_id = NONE` by
    (Cases_on `ALOOKUP flips source.inst_id` >> simp[] >>
     rename1 `ALOOKUP flips source.inst_id = SOME info` >> PairCases_on `info` >>
     drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >>
     fs[combinTheory.o_DEF] >> metis_tac[]) >>
  `inst_wf source` by fs[ao_place_def] >>
  (Cases_on `MEM source.inst_id removes`
   >- (drule_all ao_cmp_remove_lookup_cert >> strip_tac >>
       `LENGTH source.inst_operands = 1` by fs[inst_wf_def] >>
       drule_all (REWRITE_RULE [GSYM ssa_form_def] ao_cmp_removed_shape) >> strip_tac >>
       simp[ao_cmp_flip_apply_inst_def, ao_waiting_def] >> metis_tac[IN_UNION])) >>
  Cases_on `ALOOKUP named source.inst_id`
  >- simp[ao_cmp_flip_apply_inst_def, ao_waiting_def] >>
  rename1 `ALOOKUP named source.inst_id = SOME info` >> PairCases_on `info` >>
  drule_all ao_cmp_insert_apply >> strip_tac >>
  `LENGTH source.inst_operands = 1` by fs[inst_wf_def] >>
  drule_all ao_cmp_named_shape >> strip_tac >>
  rename1 `fresh IN set next.irs_used_vars DIFF set supply.irs_used_vars` >>
  `~MEM fresh (fn_ir_vars f0)` by
    (strip_tac >> fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     qpat_assum `!x. MEM x (fn_ir_vars f0) ==> _` drule >> fs[]) >>
  simp[ao_waiting_def] >> metis_tac[IN_UNION]
QED
Resume ao_cmp_flip_place_inv[place]:
  Cases_on `!u. MEM u chunk ==> ALOOKUP flips u.inst_id = NONE /\
            ~MEM u.inst_id removes /\ ALOOKUP named u.inst_id = NONE`
  >- (`FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk) = chunk` by
        (qpat_x_assum `!u. MEM u chunk ==> ALOOKUP _ _ = NONE /\ _` mp_tac >>
         rpt (pop_assum kall_tac) >> Induct_on `chunk` >>
         simp[] >> metis_tac[ao_cmp_untouched_apply]) >>
      `!u. MEM u chunk ==>
        DISJOINT (set (operand_vars u.inst_operands)) (ao_cmp_flipped (dfg_build_function g) out flips) /\
        DISJOINT (set u.inst_outputs) (ao_cmp_flipped (dfg_build_function g) out flips)` by
        (rpt strip_tac >>
         mp_tac (Q.INST [`fn` |-> `g`, `insts` |-> `out`, `inst` |-> `u`,
           `fs` |-> `flips`, `rs` |-> `removes`, `ins` |-> `inserts`,
           `s` |-> `supply`, `s'` |-> `supply'`, `ns` |-> `named`] ao_cmp_untouched_vars) >>
         fs[ssa_form_def] >> metis_tac[]) >>
      asm_simp_tac bool_ss [] >> irule ao_place_other_rel >>
      qexists_tac `ao_value_rel truthy flipped` >> asm_simp_tac bool_ss [] >>
      (conj_tac
       >-
         (rpt strip_tac >>
          `x NOTIN ao_cmp_flipped (dfg_build_function g) out flips` by
            (qpat_assum `!u. MEM u chunk ==> DISJOINT _ _ /\ _` drule >> strip_tac >>
             fs[DISJOINT_ALT, MEM_operand_vars_eq_Var] >> metis_tac[]) >>
          fs[ao_value_rel_def]) >>
       rpt strip_tac >>
       `?j. MEM j chunk /\ j.inst_outputs = source.inst_outputs` by
         (fs[ao_place_def] >> metis_tac[]) >>
       `x NOTIN ao_cmp_flipped (dfg_build_function g) out flips` by
         (qpat_assum `!u. MEM u chunk ==> DISJOINT _ _ /\ _` drule >> strip_tac >>
          fs[DISJOINT_ALT] >> metis_tac[]) >>
       fs[ao_value_rel_def])) >>
  Cases_on `source = i` >- suspend "producer_place" >>
  suspend "user_place"
QED
Resume ao_cmp_flip_place_inv[producer_place]:
  imp_res_tac LIST_REL_LENGTH >>
  `src = bb` by (fs[ao_fold_shape_def, MEM_ZIP] >> metis_tac[inst_in_unique_block, EL_MEM]) >>
  `ALL_DISTINCT (MAP FST (ZIP (src.bb_instructions,parts)))` by
    (fs[MAP_ZIP, ao_fold_shape_def] >> metis_tac[fn_inst_ids_block_distinct, ALL_DISTINCT_MAP]) >>
  `chunk = out` by (fs[Abbr `parts`] >> metis_tac[alistTheory.ALOOKUP_ALL_DISTINCT_MEM, optionTheory.SOME_11]) >>
  qpat_assum `ao_place _ _ _ _ src source chunk` (assume_tac o REWRITE_RULE [ASSUME ``source = i:instruction``, ASSUME ``chunk = out:instruction list``, ASSUME ``src = bb:basic_block``]) >>
  mp_tac (Q.INST [`bb` |-> `src`] ao_cmp_flip_own_place) >> asm_simp_tac bool_ss []
QED
Resume ao_cmp_flip_place_inv[user_place]:
  qabbrev_tac `changed = ao_cmp_flipped (dfg_build_function g) out flips` >>
  `?action. MEM action flips` by (Cases_on `flips` >> fs[NULL_EQ] >> metis_tac[MEM]) >>
  drule_all algebraicOptCmpPairProofsTheory.ao_cmp_flip_scan_flip_pair >>
  disch_then (Q.X_CHOOSE_THEN `producer` (map_every assume_tac o CONJUNCTS)) >>
  `?x. producer.inst_outputs = [x] /\ is_comparator producer.inst_opcode /\ x IN changed` by
    (PairCases_on `action` >> drule algebraicOptCmpScanProofsTheory.ao_cmp_flip_cert_origin >>
     strip_tac >> qexists_tac `v` >> asm_simp_tac bool_ss [] >>
     simp[Abbr `changed`, ao_cmp_flipped_def] >>
     qexistsl_tac [`producer`, `(action0,action1,action2,action3)`] >> gvs[]) >>
  `changed = {x}` by
    (simp_tac bool_ss [EXTENSION, IN_SING] >> gen_tac >> eq_tac
     >- (disch_then (mp_tac o REWRITE_RULE [REWRITE_RULE [markerTheory.Abbrev_def]
           (ASSUME ``Abbrev (changed = ao_cmp_flipped (dfg_build_function g) out flips)``)]) >>
         disch_then (strip_assume_tac o MATCH_MP ao_cmp_flipped_source) >>
         rename1 `ao_cmp_source _ other _ _ y _` >>
         qpat_assum `ao_cmp_source _ other _ _ y _`
           (strip_assume_tac o REWRITE_RULE [algebraicOptCmpScanProofsTheory.ao_cmp_source_def]) >>
         `other = producer` by (fs[SUBSET_DEF] >> metis_tac[fn_insts_id_unique]) >> gvs[]) >>
     strip_tac >> simp[]) >>
  `MEM x i.inst_outputs` by
    (drule_all ao_place_inv_outputs >> strip_tac >>
     `producer = j` by (fs[SUBSET_DEF] >> metis_tac[fn_insts_id_unique]) >> fs[]) >>
  `~MEM x source.inst_outputs` by
    metis_tac[allocaRemapSSATheory.ssa_unique_output, wf_ssa_def, MEM_fn_insts] >>
  `!u. MEM u chunk /\ MEM (Var x) u.inst_operands ==> is_truthy_inst u.inst_opcode` by
    (rpt strip_tac >>
     `x IN ao_cmp_flipped (dfg_build_function g) (fn_insts g) flips` by
       (simp_tac (srw_ss()) [ao_cmp_flipped_def] >> qexistsl_tac [`producer`,`action`] >>
        fs[SUBSET_DEF] >> metis_tac[MEM]) >>
     `MEM u (fn_insts g)` by metis_tac[] >>
     drule_all (REWRITE_RULE [MEM_operand_vars_eq_Var] ao_cmp_flipped_read_opcode) >>
     simp_tac bool_ss [is_truthy_inst_def] >> metis_tac[]) >>
  `ao_place ctx f0 s0 (ao_value_rel (truthy UNION {x}) flipped) src source chunk` by
    (irule ao_place_more_truthy >> simp[SUBSET_DEF] >> metis_tac[]) >>
  `!u. MEM u chunk ==> ALOOKUP flips u.inst_id = NONE` by
    (rpt strip_tac >> Cases_on `ALOOKUP flips u.inst_id` >> simp[] >>
     rename1 `ALOOKUP flips u.inst_id = SOME act` >> PairCases_on `act` >>
     drule alistTheory.ALOOKUP_MEM >> strip_tac >>
     drule_all algebraicOptCmpScanProofsTheory.ao_cmp_flip_scan_flip_origin >> strip_tac >>
     `u.inst_id = i.inst_id` by metis_tac[] >>
     `LIST_REL (\j c. ?v. MEM v c /\ v.inst_id = j.inst_id) src.bb_instructions parts` by
       (irule LIST_REL_mono >> goal_assum (drule_at Any) >> simp[ao_place_def] >> metis_tac[]) >>
     `u.inst_id = source.inst_id` by
       (irule ao_place_inv_owner >> rpt (goal_assum (drule_at Any)) >> simp[MEM_MAP] >> metis_tac[]) >>
     metis_tac[MEM_fn_insts, fn_insts_id_unique, wf_function_def]) >>
  `ALL_DISTINCT (FLAT (MAP (\u. u.inst_outputs) (fn_insts g)))` by fs[ssa_form_def] >>
  `EVERY inst_wf chunk` by fs[ao_place_def] >>
  `!u. MEM u chunk /\ (u.inst_opcode = ISZERO \/ u.inst_opcode = ASSERT) ==>
        LENGTH u.inst_operands = 1` by (rpt strip_tac >> fs[EVERY_MEM] >> metis_tac[ao_inst_wf_unary]) >>
  `!u. MEM u chunk /\ MEM u.inst_id removes ==> u.inst_operands = [Var x]` by
    (rpt strip_tac >> `MEM u (fn_insts g)` by metis_tac[] >>
     `LENGTH u.inst_operands = 1` by metis_tac[] >>
     drule_all ao_cmp_removed_shape >> fs[GSYM markerTheory.Abbrev_def] >> metis_tac[IN_SING]) >>
  `!u v id z. MEM u chunk /\ ALOOKUP named u.inst_id = SOME (v,id,z) ==>
        u.inst_operands = [Var v] /\ v = x` by
    (rpt strip_tac >> `MEM u (fn_insts g)` by metis_tac[] >>
     drule_all ao_cmp_insert_apply >> strip_tac >>
     `LENGTH u.inst_operands = 1` by metis_tac[] >>
     drule_all ao_cmp_named_shape >> fs[GSYM markerTheory.Abbrev_def] >> metis_tac[IN_SING]) >>
  qabbrev_tac `replay = FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk)` >>
  `!u v. MEM u chunk /\ MEM (Var v) u.inst_operands ==>
        ?j. MEM j replay /\ MEM (Var v) j.inst_operands` by
    (rpt strip_tac >>
     `?j. MEM j (ao_cmp_flip_apply_inst flips removes named u) /\ MEM (Var v) j.inst_operands`
       suffices_by (simp[Abbr `replay`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> metis_tac[]) >>
     `ALOOKUP flips u.inst_id = NONE` by metis_tac[] >>
     Cases_on `MEM u.inst_id removes`
     >- (gvs[ao_cmp_flip_apply_inst_def] >> metis_tac[]) >>
     Cases_on `ALOOKUP named u.inst_id` >> simp[ao_cmp_flip_apply_inst_def] >>
     rename1 `ALOOKUP named u.inst_id = SOME alloc` >> PairCases_on `alloc` >>
     qpat_assum `!u v id z. MEM u chunk /\ ALOOKUP named u.inst_id = _ ==> _` drule_all >>
     strip_tac >> gvs[RIGHT_AND_OVER_OR, EXISTS_OR_THM]) >>
  `?j. MEM j replay /\ MEM (Var x) j.inst_operands` by
    (qpat_assum `~!u. MEM u chunk ==> _` mp_tac >> simp[NOT_FORALL_THM, NOT_IMP] >>
     disch_then (Q.X_CHOOSE_THEN `reader` (CONJUNCTS_THEN2 assume_tac assume_tac)) >>
     `ALOOKUP flips reader.inst_id = NONE` by metis_tac[] >>
     Cases_on `ALOOKUP named reader.inst_id` >- (fs[] >> metis_tac[MEM]) >>
     rename1 `ALOOKUP named reader.inst_id = SOME alloc` >> PairCases_on `alloc` >>
     metis_tac[MEM]) >>
  `x NOTIN flipped /\ MEM x (fn_ir_vars f0)` by
    (fs[DISJOINT_ALT, fn_ir_vars_member, unitLabelMapIdentityTheory.fn_insts_MEM] >> metis_tac[]) >>
  `set chunk SUBSET set (fn_insts g)` by simp[SUBSET_DEF] >>
  `!u v id z. MEM u chunk /\ ALOOKUP named u.inst_id = SOME (v,id,z) ==> u.inst_opcode = ASSERT` by
    (rpt strip_tac >> `MEM u (fn_insts g)` by metis_tac[] >> drule_all ao_cmp_insert_apply >> simp[]) >>
  `source.inst_opcode <> PHI /\ ~is_terminator source.inst_opcode` by
    (`?u. MEM u chunk /\ (u.inst_opcode = ISZERO \/ u.inst_opcode = ASSERT)` by
     (qpat_assum `~!u. MEM u chunk ==> _` mp_tac >> simp[NOT_FORALL_THM, NOT_IMP] >>
     strip_tac >> qexists_tac `u` >> Cases_on `ALOOKUP named u.inst_id` >- metis_tac[] >>
     rename1 `ALOOKUP named u.inst_id = SOME alloc` >> PairCases_on `alloc` >> metis_tac[]) >>
     rename1 `MEM edited chunk` >>
     qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _`
       (fn th => map_every (mp_tac o Q.SPEC `edited` o SIMP_RULE (srw_ss()) [EVERY_MEM])
          [cj 2 (REWRITE_RULE [ao_place_def] th), cj 4 (REWRITE_RULE [ao_place_def] th)]) >>
     asm_simp_tac (srw_ss()) [is_terminator_def] >> metis_tac[]) >>
  `EVERY (\j. j.inst_opcode <> PHI /\ ~is_terminator j.inst_opcode) replay` by
    (simp[Abbr `replay`, EVERY_FLAT, EVERY_MAP, EVERY_MEM] >> rpt strip_tac >>
     rename1 `MEM new_inst (ao_cmp_flip_apply_inst flips removes named old_inst)` >>
     mp_tac (Q.INST [`inst` |-> `old_inst`, `flips` |-> `flips`, `removes` |-> `removes`, `named` |-> `named`] ao_cmp_flip_apply_inst_structure) >>
     impl_tac >- metis_tac[] >> simp_tac bool_ss [EVERY_MEM] >>
     qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _`
       (fn th => map_every mp_tac [cj 2 (REWRITE_RULE [ao_place_def] th), cj 4 (REWRITE_RULE [ao_place_def] th)]) >>
     simp_tac bool_ss [EVERY_MEM] >> metis_tac[]) >>
  `EVERY inst_wf replay` by
    (simp[Abbr `replay`, EVERY_FLAT, EVERY_MAP] >> ONCE_REWRITE_TAC[EVERY_MEM] >> rpt strip_tac >>
     BETA_TAC >> rename1 `MEM old_member chunk` >>
     `MEM old_member (fn_insts g) /\ inst_wf old_member /\ ALOOKUP flips old_member.inst_id = NONE` by metis_tac[EVERY_MEM] >>
     Cases_on `MEM old_member.inst_id removes` >-
       (`old_member.inst_opcode = ISZERO` by metis_tac[] >>
        qpat_x_assum `inst_wf old_member` mp_tac >> simp[ao_cmp_flip_apply_inst_def, inst_wf_def]) >>
     Cases_on `ALOOKUP named old_member.inst_id` >- simp[ao_cmp_flip_apply_inst_def] >>
     rename1 `ALOOKUP named old_member.inst_id = SOME alloc` >> PairCases_on `alloc` >> drule_all ao_cmp_inserted_wf >> simp[]) >>
  qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _`
    (assume_tac o cj 8 o REWRITE_RULE [ao_place_def]) >>
  qpat_assum `Abbrev (replay = _)` (assume_tac o REWRITE_RULE [markerTheory.Abbrev_def]) >>
  mp_tac (Q.INST [`fn` |-> `g`, `insts` |-> `out`, `supply'` |-> `next`,
    `f0` |-> `f0`, `bb` |-> `src`, `i` |-> `source`, `applied` |-> `replay`]
    ao_cmp_applied_available) >>
  (impl_tac >- (rpt conj_tac >> first_assum ACCEPT_TAC) >> disch_then assume_tac) >>
  `!new_inst. MEM new_inst replay /\ (new_inst.inst_opcode = ADDRESS \/ new_inst.inst_opcode = SIGNEXTEND) ==>
        MEM new_inst chunk` by
    (simp[Abbr `replay`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >> rpt strip_tac >>
     rename1 `MEM emitted (ao_cmp_flip_apply_inst flips removes named old_inst)` >>
     `MEM old_inst (fn_insts g) /\ ALOOKUP flips old_inst.inst_id = NONE` by metis_tac[] >>
     (Cases_on `old_inst.inst_opcode = emitted.inst_opcode`
     >- (qpat_x_assum `MEM emitted (ao_cmp_flip_apply_inst flips removes named old_inst)` mp_tac >>
         Cases_on `MEM old_inst.inst_id removes`
         >- (simp[ao_cmp_flip_apply_inst_def] >> disch_then SUBST_ALL_TAC >> fs[]) >>
         Cases_on `ALOOKUP named old_inst.inst_id` >- (simp[ao_cmp_flip_apply_inst_def] >> metis_tac[]) >>
         rename1 `ALOOKUP named old_inst.inst_id = SOME allocation` >> PairCases_on `allocation` >>
         drule_all ao_cmp_insert_apply >> simp[]) >>
     `EVERY (\z. z.inst_opcode <> emitted.inst_opcode) (ao_cmp_flip_apply_inst flips removes named old_inst)` by
       (irule apply_flip_opcode_absence >> simp[] >>
        mp_tac (Q.INST [`dfg` |-> `dfg_build_function g`, `xs` |-> `out`,
          `excluded` |-> `emitted.inst_opcode`] cmp_flip_scan_opcode_absence) >> simp[]) >>
     qpat_x_assum `EVERY _ (ao_cmp_flip_apply_inst flips removes named old_inst)` mp_tac >>
     simp[EVERY_MEM] >> disch_then drule >> simp[])) >>
  `(!j. MEM j replay /\ j.inst_opcode = ADDRESS ==> source.inst_opcode = ADDRESS) /\
    (!j w v. MEM j replay /\ j.inst_opcode = SIGNEXTEND /\ j.inst_operands = [Lit w; v] ==>
      source.inst_opcode = SIGNEXTEND /\ ?y. source.inst_operands = [Lit w; y])` by
    (qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _`
       (fn th => map_every assume_tac [cj 9 (REWRITE_RULE [ao_place_def] th), cj 10 (REWRITE_RULE [ao_place_def] th)]) >>
     metis_tac[]) >>
  qpat_x_assum `replay = FLAT _` (fn th => simp_tac bool_ss [Once ao_place_def, GSYM th]) >>
  reverse (rpt conj_tac)
  >- (rpt gen_tac >> strip_tac >> conj_tac >- suspend "user_run" >>
      asm_simp_tac bool_ss [])
  >~ [`?j. MEM j replay /\ j.inst_id = source.inst_id /\ j.inst_outputs = source.inst_outputs`] >-
    (qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _` (strip_assume_tac o cj 6 o REWRITE_RULE [ao_place_def]) >>
     rename1 `owner.inst_id = source.inst_id` >> `ALOOKUP flips owner.inst_id = NONE` by metis_tac[] >>
     simp[NoAsms, Abbr `replay`, MEM_FLAT, MEM_MAP, PULL_EXISTS] >>
     qexistsl_tac [`LAST (ao_cmp_flip_apply_inst flips removes named owner)`, `owner`] >>
     PURE_ASM_REWRITE_TAC[ao_cmp_flip_apply_inst_def] >> rpt CASE_TAC >> simp[])
  >~ [`!j v. MEM j replay /\ MEM v j.inst_outputs ==> MEM v source.inst_outputs \/ ~MEM v (fn_ir_vars f0)`] >-
    (rpt gen_tac >> strip_tac >>
     `MEM x' (FLAT (MAP (\u. u.inst_outputs) replay))` by (simp[MEM_FLAT,MEM_MAP] >> metis_tac[]) >>
     qpat_x_assum `MEM x' (FLAT _)` mp_tac >> simp_tac bool_ss [Abbr `replay`] >>
     disch_then (strip_assume_tac o MATCH_MP algebraicOptSsaCmpProofsTheory.ao_cmp_flip_apply_output_mem) >>
     qpat_assum `ao_place _ _ _ (ao_value_rel truthy flipped) _ _ _` (assume_tac o cj 7 o REWRITE_RULE [ao_place_def]) >>
     fs[MEM_FLAT, MEM_MAP, ir_supply_covers_fn_def, list_subset_def, EVERY_MEM] >>
     metis_tac[ao_cmp_named_lookup, IN_DIFF]) >>
  TRY (first_assum ACCEPT_TAC) >> asm_simp_tac bool_ss [] >>
  qpat_assum `EVERY (\j. j.inst_opcode <> PHI /\ _) replay` mp_tac >> rpt (pop_assum kall_tac) >>
  simp_tac (srw_ss()) [EVERY_MEM] >> metis_tac[]
QED
Resume ao_cmp_flip_place_inv[user_run]:
  strip_tac >>
  `ao_value_rel truthy (flipped UNION changed) x (lookup_var x s) (lookup_var x t)` by
    metis_tac[] >>
  qabbrev_tac `old = case lookup_var x s of NONE => t
                         | SOME w => update_var x (bool_to_word (w <> 0w)) t` >>
  `ao_same_frame s old` by
    (Cases_on `lookup_var x s` >> fs[Abbr `old`, ao_same_frame_def, state_equiv_def,
       execution_equiv_def, update_var_def]) >>
  `ao_cmp_state_rel (set supply'.irs_used_vars DIFF set supply.irs_used_vars) changed old t` by
    (simp[algebraicOptCmpSimulationProofsTheory.ao_cmp_state_rel_def, Abbr `old`] >>
     qpat_assum `ao_value_rel truthy (flipped UNION changed) x _ _` mp_tac >>
     qpat_assum `changed = {x}` SUBST1_TAC >> rpt (pop_assum kall_tac) >>
     Cases_on `lookup_var x s` >> simp[ao_value_rel_def] >> strip_tac >>
     simp[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE,
          stateFrameTheory.execution_frame_def, bool_to_word_def] >>
     rpt strip_tac >> Cases_on `v = x` >> gvs[bool_to_word_def] >>
     rename1 `lookup_var _ s = SOME word` >> qexists_tac `word <> 0w` >>
     Cases_on `word = 0w` >> simp[bool_to_word_def]) >>
  `!u v. MEM u chunk /\ MEM (Var v) u.inst_operands /\ MEM v (fn_ir_vars f0) ==>
        ao_value_rel (truthy UNION {x}) flipped v (lookup_var v s) (lookup_var v old)` by
    (rpt strip_tac >>
     `ao_value_rel truthy (flipped UNION changed) v (lookup_var v s) (lookup_var v t)` by metis_tac[] >>
     pop_assum mp_tac >> Cases_on `v = x` >> Cases_on `lookup_var x s` >>
     asm_simp_tac (srw_ss()) [Abbr `old`, ao_value_rel_def, ao_main_lookup_def,
       lookup_var_def, update_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
     fs[lookup_var_def] >> rw[bool_to_word_def]) >>
  qpat_assum `ao_place _ _ _ (ao_value_rel (truthy UNION {x}) flipped) _ _ _`
    (mp_tac o Q.SPECL [`n`,`k`,`s`,`old`] o List.last o CONJUNCTS o REWRITE_RULE [ao_place_def]) >>
  asm_simp_tac bool_ss [] >> impl_tac >- metis_tac[] >> strip_tac >>
  `old.vs_current_bb = t.vs_current_bb /\ old.vs_prev_bb = t.vs_prev_bb` by
    (Cases_on `lookup_var x s` >> simp[Abbr `old`, update_var_def]) >>
  mp_tac (Q.INST [`fn` |-> `g`, `insts` |-> `out`, `s` |-> `old`,
     `ignored` |-> `set supply'.irs_used_vars DIFF set supply.irs_used_vars`] ao_cmp_applied_chunk) >>
  asm_simp_tac bool_ss [GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
     (ASSUME ``Abbrev (changed = ao_cmp_flipped (dfg_build_function g) out flips)``)),
     GSYM (REWRITE_RULE [markerTheory.Abbrev_def]
     (ASSUME ``Abbrev (replay = FLAT (MAP (ao_cmp_flip_apply_inst flips removes named) chunk))``))] >>
  disch_then (DISJ_CASES_THEN2 strip_assume_tac assume_tac)
  >- (qpat_assum `lift_result _ _ _ (step_inst k ctx source s) (ao_cmp_exec_chunk k ctx chunk old)` mp_tac >>
      qpat_assum `ao_cmp_exec_chunk k ctx chunk old = Error _` (PURE_REWRITE_TAC o single) >>
      qpat_assum `!e. step_inst k ctx source s <> Error e` mp_tac >>
      rpt (pop_assum kall_tac) >> Cases_on `step_inst k ctx source s` >> simp[lift_result_def]) >>
  `!v. MEM v source.inst_outputs ==> MEM v supply.irs_used_vars` by
    (fs[ir_supply_covers_fn_def, list_subset_def, EVERY_MEM, fn_ir_vars_member] >> metis_tac[]) >>
  qpat_assum `lift_result _ _ _ (step_inst _ _ _ _) _` mp_tac >>
  qpat_assum `lift_result _ _ _ (ao_cmp_exec_chunk _ _ chunk old) _` mp_tac >>
  qpat_assum `!e. step_inst _ _ _ _ <> Error e` mp_tac >>
  qpat_assum `!v. MEM v source.inst_outputs ==> MEM v supply.irs_used_vars` mp_tac >>
  qpat_assum `~MEM x source.inst_outputs` mp_tac >> rpt (pop_assum kall_tac) >> rpt strip_tac >>
  Cases_on `ao_cmp_exec_chunk k ctx chunk old` >> Cases_on `step_inst k ctx source s` >>
  FULL_SIMP_TAC bool_ss [lift_result_def, exec_result_distinct] >>
  Cases_on `ao_cmp_exec_chunk k ctx replay t` >>
  FULL_SIMP_TAC bool_ss [lift_result_def, exec_result_distinct] >>
  fs[ao_same_frame_def, state_equiv_def, execution_equiv_def,
     algebraicOptCmpSimulationProofsTheory.ao_cmp_state_rel_def] >>
  rpt strip_tac
  >~ [`ao_value_rel _ _ _ _ _`] >-
    (`x' <> x /\ MEM x' supply.irs_used_vars` by metis_tac[] >>
     qpat_assum `!u. _ ==> if u = x then _ else _` (qspec_then `x'` mp_tac) >>
     simp_tac (srw_ss()) [ASSUME ``x' <> (x:string)``, ASSUME ``MEM x' supply.irs_used_vars``] >>
     disch_then (SUBST1_TAC o SYM) >>
     qpat_assum `!u. MEM u source.inst_outputs ==> ao_value_rel _ _ _ _ _`
       (qspec_then `x'` mp_tac) >>
     simp_tac (srw_ss()) [ao_value_rel_def, ASSUME ``x' <> (x:string)``,
        ASSUME ``MEM x' source.inst_outputs``]) >>
  first_assum ACCEPT_TAC
QED
Finalise ao_cmp_flip_place_inv

(* The comparator arm: the hypothesis of ao_visit_tracks_all and ao_fold_wf.
   It is ao_comparator_put_inv, then ao_cmp_flip_place_inv. *)
Theorem ao_visit_comparator_tracks:
  !ctx f0 s0 ra. ao_visit_tracks ctx f0 s0 ra is_comparator
Proof
  simp[ao_visit_tracks_def] >> rpt strip_tac >> PairCases_on `p` >> fs[] >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM (p0,p1,p2) (ao_places f0) /\ ~MEM p2 (MAP (SND o SND) rest)` by
    fs[GSYM ao_places_ids, algebraicOptSupplyProofsTheory.ao_fn_inst_ids_distinct_alt, ALL_DISTINCT_APPEND, MEM_APPEND] >>
  Cases_on `FIND (\u. u.inst_id = p2) (fn_insts g)`
  >- (drule ao_places_member >> strip_tac >>
      `MEM i (fn_insts f0)` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
      drule_all ao_place_inv_outputs >> fs[mem2varBlockSimHelpersTheory.FIND_NONE_EVERY, EVERY_MEM] >> metis_tac[]) >>
  drule venomInstTheory.FIND_MEM >> drule venomInstTheory.FIND_P >> disch_then (assume_tac o BETA_RULE) >> strip_tac >>
  rename1 `FIND _ _ = SOME j` >> `is_comparator j.inst_opcode` by metis_tac[] >>
  drule_all ao_place_inv_slot >> strip_tac >> rename1 `get_instruction _ _ = SOME src` >>
  `j = src` by (qpat_assum `is_comparator j.inst_opcode` (strip_assume_tac o REWRITE_RULE [is_comparator_def]) >>
     fs[] >> metis_tac[]) >>
  `MEM j (fn_insts f0)` by (fs[get_instruction_def, AllCaseEqs()] >> metis_tac[MEM_fn_insts, EL_MEM]) >>
  `DISJOINT (set j.inst_outputs) flipped` by (fs[DISJOINT_ALT, wf_ssa_def, combinTheory.o_DEF] >> metis_tac[allocaRemapSSATheory.ssa_unique_output]) >>
  Cases_on `ao_alloc_fresh supply` >> rename1 `ao_alloc_fresh supply = (fr,next)` >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `d = dfg_build_function (ao_put p2 [ao_resolve_iszero_inst live j] g)` >>
  qabbrev_tac `out = ao_transform_inst d ra p0 p1 live fr j` >>
  RULE_ASSUM_TAC (REWRITE_RULE [markerTheory.Abbrev_def]) >> drule_all ao_comparator_put_inv >> strip_tac >>
  rename1 `MEM (src_bb,dst_bb) (ZIP (f0.fn_blocks,_))` >>
  rename1 `MEM (j,out) (ZIP (src_bb.bb_instructions,parts))` >>
  qpat_x_assum `d = _` SUBST_ALL_TAC >> drule_all ao_visit_comparator_put >> strip_tac >>
  Cases_on `ao_cmp_flip_scan (dfg_build_function (ao_put p2 out g)) out` >> PairCases_on `r` >>
  qexistsl_tac [`truthy`, `flipped UNION ao_cmp_flipped (dfg_build_function (ao_put p2 out g)) out q`] >>
  simp[NoAsms, SUBSET_REFL, SUBSET_UNION] >>
  `set out SUBSET set (fn_insts (ao_put p2 out g))` by
    (simp[NoAsms, SUBSET_DEF] >> rpt strip_tac >> drule_all ao_put_member >> simp[]) >>
  `!u. MEM u out /\ is_comparator u.inst_opcode ==> u.inst_id = j.inst_id /\ out = [u]` by
    (rpt strip_tac
     >- (qpat_assum `!u. MEM u out /\ _ ==> u.inst_id = p2` (qspec_then `u` mp_tac) >> simp[]) >>
     qpat_x_assum `out = _` SUBST_ALL_TAC >>
     irule ao_transform_inst_comparator_singleton >> asm_simp_tac bool_ss []) >>
  `ao_cmp_flip_function_supply (dfg_build_function (ao_put p2 out g)) next out (ao_put p2 out g) =
    (g',supply')` by
    (qpat_assum `ao_visit _ _ _ _ = ao_cmp_flip_function_supply _ _ _ _` (SUBST1_TAC o SYM) >>
     first_assum ACCEPT_TAC) >>
  qpat_x_assum `out = _` kall_tac >> qpat_x_assum `j = src` (SUBST_ALL_TAC o SYM) >>
  mp_tac (Q.INST [`g` |-> `ao_put p2 out g`, `supply` |-> `next`,
    `i` |-> `j`, `flips` |-> `q`, `removes` |-> `r0`, `inserts` |-> `r1`,
    `flipped'` |-> `flipped UNION ao_cmp_flipped (dfg_build_function (ao_put p2 out g)) out q`]
    ao_cmp_flip_place_inv) >>
  asm_simp_tac bool_ss [] >>
  impl_tac >- (qexistsl_tac [`src_bb`, `dst_bb`, `parts`] >> asm_simp_tac bool_ss []) >>
  simp[]
QED

(* If the comparator arm keeps every place in step with f0, every visit
   does. *)
Theorem ao_visit_tracks_all:
  !ctx f0 s0 ra.
    ao_visit_tracks ctx f0 s0 ra is_comparator ==>
    ao_visit_tracks ctx f0 s0 ra (K T)
Proof
  rpt gen_tac >> strip_tac >> simp[ao_visit_tracks_def] >> rpt strip_tac >>
  qpat_assum `ao_place_inv _ _ _ _ _ _ _ _`
    (strip_assume_tac o REWRITE_RULE [ao_place_inv_def, ao_fold_shape_def]) >>
  `MEM (SND (SND p)) (MAP (\i. i.inst_id) (fn_insts f0))` by
    (rewrite_tac[GSYM ao_places_ids] >> simp[MEM_MAP, PULL_EXISTS] >>
     qexists_tac `p` >> simp[MEM_APPEND]) >>
  `?j. MEM j (fn_insts g) /\ j.inst_id = SND (SND p)` by
    (fs[MEM_MAP] >> drule_all ao_place_inv_outputs >> metis_tac[]) >>
  Cases_on `FIND (\i. i.inst_id = SND (SND p)) (fn_insts g)`
  >- (`!xs. FIND (\i. i.inst_id = SND (SND p)) xs = NONE <=>
            ~EXISTS (\i. i.inst_id = SND (SND p)) xs` by (Induct >> rw[FIND_thm]) >>
      fs[EVERY_MEM] >> metis_tac[]) >>
  rename1 `FIND _ _ = SOME i` >>
  drule venomInstTheory.FIND_MEM >> strip_tac >>
  drule venomInstTheory.FIND_P >> disch_then (assume_tac o CONV_RULE BETA_CONV) >>
  (Cases_on `is_comparator i.inst_opcode`
   >- (qpat_x_assum `ao_visit_tracks _ _ _ _ is_comparator`
         (qspecl_then [`truthy`, `flipped`, `p`, `rest`, `g`, `supply`, `g'`, `supply'`] mp_tac o
          REWRITE_RULE [ao_visit_tracks_def]) >>
       impl_tac >- (simp[] >> metis_tac[fn_insts_id_unique]) >> simp[])) >>
  (Cases_on `i.inst_opcode = EXTCODESIZE`
   >- (drule_all ao_visit_extcodesize_tracks >> strip_tac >>
       qexistsl_tac [`truthy'`, `flipped`] >> simp[SUBSET_REFL])) >>
  qabbrev_tac `live = ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)` >>
  qabbrev_tac `inst = ao_resolve_iszero_inst live i` >>
  qabbrev_tac `dfg = dfg_build_function (ao_put i.inst_id [inst] g)` >>
  `inst.inst_opcode = i.inst_opcode` by simp[Abbr `inst`, ao_resolve_iszero_inst_def] >>
  Cases_on `ao_opt_producer dfg inst` >- suspend "no_producer" >>
  suspend "producer"
QED
Resume ao_visit_tracks_all[no_producer]:
  `i.inst_opcode <> BALANCE` by
    (strip_tac >> qpat_x_assum `ao_opt_producer dfg inst = NONE`
       (mp_tac o REWRITE_RULE [ao_opt_producer_def]) >>
     asm_simp_tac bool_ss [] >> BasicProvers.every_case_tac >> simp[]) >>
  Cases_on `MEM i.inst_opcode
    [SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND; MUL;
     Div; SDIV; Mod; SMOD; OR; EQ]` >- suspend "peephole" >>
  suspend "identity"
QED
Resume ao_visit_tracks_all[peephole]:
  FULL_SIMP_TAC bool_ss [Abbr `dfg`, Abbr `inst`, Abbr `live`] >>
  drule_all (Q.INST [`inst` |-> `ao_resolve_iszero_inst
      (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)) i`]
      ao_visit_peephole_tracks |> SIMP_RULE bool_ss []) >> strip_tac >>
  qexistsl_tac [`truthy'`, `flipped`] >> simp[SUBSET_REFL]
QED
Resume ao_visit_tracks_all[identity]:
  `~MEM i.inst_opcode
    [BALANCE; EXTCODESIZE; SHL; SHR; SAR; SIGNEXTEND; Exp; ADD; SUB; XOR; AND;
     MUL; Div; SDIV; Mod; SMOD; OR; EQ]` by fs[] >>
  drule_all ao_visit_identity_tracks >> strip_tac >>
  qexistsl_tac [`truthy'`, `flipped`] >> simp[SUBSET_REFL]
QED
Resume ao_visit_tracks_all[producer]:
  rename1 `ao_opt_producer dfg inst = SOME out` >>
  `i.inst_opcode = BALANCE \/ i.inst_opcode = SIGNEXTEND` by
    (qpat_assum `ao_opt_producer dfg inst = SOME out` (mp_tac o REWRITE_RULE [ao_opt_producer_def]) >>
     asm_simp_tac bool_ss [] >> rpt (IF_CASES_TAC >> fs[])) >>
  FULL_SIMP_TAC bool_ss [Abbr `dfg`, Abbr `inst`, Abbr `live`] >>
  mp_tac (Q.INST [`inst` |-> `ao_resolve_iszero_inst
      (ao_live_targets (dfg_build_function g) (ao_compute_fn_iszero_targets f0)) i`]
      ao_visit_producer_tracks) >> simp[]
QED
Finalise ao_visit_tracks_all

(* ===== The fold ===== *)

Theorem ao_fold_tracks:
  !rest truthy flipped g supply g' supply'.
    wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
    ao_ranges_sound ctx f0 s0 ra /\
    ao_visit_tracks ctx f0 s0 ra (K T) /\
    ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
    FOLDL (ao_visit ra (ao_compute_fn_iszero_targets f0)) (g,supply) rest =
      (g',supply') ==>
    ?truthy' flipped'.
      truthy SUBSET truthy' /\ flipped SUBSET flipped' /\
      ao_place_inv ctx f0 s0 truthy' flipped' [] g' supply'
Proof
  Induct_on `rest`
  >- (simp[] >> rpt strip_tac >> qexistsl_tac [`truthy`,`flipped`] >> simp[]) >>
  simp[] >> rpt gen_tac >> strip_tac >>
  Cases_on `ao_visit ra (ao_compute_fn_iszero_targets f0) (g,supply) h` >>
  fs[] >>
  rename1 `ao_visit _ _ (g,supply) h = (g1,s1)` >>
  qpat_assum `ao_visit_tracks _ _ _ _ _`
    (mp_tac o REWRITE_RULE [ao_visit_tracks_def]) >>
  disch_then (qspecl_then [`truthy`,`flipped`,`h`,`rest`,`g`,`supply`,`g1`,`s1`] mp_tac) >>
  simp[] >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rename1 `ao_place_inv ctx f0 s0 mid_truthy mid_flipped rest g1 s1` >>
  qpat_x_assum `!a b c d e f. _ ==> _`
    (qspecl_then [`mid_truthy`,`mid_flipped`,`g1`,`s1`,`g'`,`supply'`] mp_tac) >>
  fs[] >> impl_tac >- first_assum ACCEPT_TAC >> strip_tac >>
  rename1 `ao_place_inv ctx f0 s0 end_truthy end_flipped [] g' supply'` >>
  qexistsl_tac [`end_truthy`,`end_flipped`] >>
  metis_tac[SUBSET_TRANS]
QED

(* The fold of the pass on fn, before its last sweep.  The comparator arm is
   the one hypothesis. *)
Theorem ao_fold_wf:
  wf_function fn /\ wf_ssa fn /\ fn_inst_wf fn /\ all_reachable fn /\
  EVERY o2_label_positions_ok (fn_insts fn) /\
  ir_supply_inst_ok supply /\ ir_supply_covers_fn supply fn /\
  f0 = ao_offset_function fn /\
  (!ctx s0. ao_visit_tracks ctx f0 s0 (range_analyze fn) is_comparator) /\
  FOLDL (ao_visit (range_analyze fn) (ao_compute_fn_iszero_targets f0))
    (f0,supply) (ao_places f0) = (g,supply') ==>
  wf_function g /\ wf_ssa g /\ fn_inst_wf g
Proof
  strip_tac >>
  `wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0` by
    metis_tac[ao_offset_function_well_formed, ao_offset_function_ssa,
              algebraicOptMainShapeProofsTheory.ao_offset_function_inst_wf, ao_offset_all_reachable] >>
  `EVERY o2_label_positions_ok (fn_insts f0) /\ ir_supply_covers_fn supply f0` by
    metis_tac[algebraicOptMainShapeProofsTheory.ao_offset_function_label_contract, ao_offset_function_coverage] >>
  (Cases_on `fn_entry_label fn`
   >- (Cases_on `fn.fn_blocks` >> fs[wf_function_def, fn_has_entry_def, fn_entry_label_def, entry_block_def])) >>
  rename1 `fn_entry_label fn = SOME lbl` >>
  qabbrev_tac `s0 = init_venom_state lbl` >>
  `ao_ranges_sound (ARB:venom_context) f0 s0 (range_analyze fn)` by
    (qpat_assum `f0 = _` SUBST1_TAC >>
     mp_tac (Q.INST [`ctx` |-> `ARB:venom_context`] ao_offset_ranges_sound) >>
     simp[Abbr `s0`, init_venom_state_def, lookup_var_def]) >>
  `ao_place_inv (ARB:venom_context) f0 s0 {} {} (ao_places f0) f0 supply` by
    (irule ao_place_inv_start >> simp[Abbr `s0`, init_venom_state_def, lookup_var_def, ao_offset_entry_label]) >>
  `ao_visit_tracks (ARB:venom_context) f0 s0 (range_analyze fn) (K T)` by
    (irule ao_visit_tracks_all >> simp[]) >>
  drule_all ao_fold_tracks >> simp[] >> strip_tac >>
  metis_tac[ao_place_inv_wf]
QED

(* One block of f0 against the block of its label in the function carried, from
   related states: same frame, and every variable of f0 related by
   ao_value_rel.  The first half is the PHI step alone, for a reader that goes on
   inside the block; the second is the whole block, PHI step included.  Nothing
   here speaks of events. *)
Triviality ao_lookup_paired:
  !bs cs.
    LIST_REL (\b c. b.bb_label = c.bb_label /\ R b c) bs cs ==>
    OPTREL (R : basic_block -> basic_block -> bool)
      (lookup_block label bs) (lookup_block label cs)
Proof
  Induct >> simp[LIST_REL_CONS1, lookup_block_def, FIND_thm] >>
  rw[] >> gvs[FIND_thm, lookup_block_def] >> metis_tac[]
QED

Triviality ao_phi_chunks:
  !xs cs.
    LIST_REL (\i c. c <> [] /\
      EVERY (\u. u.inst_opcode = PHI <=> i.inst_opcode = PHI) c /\
      (i.inst_opcode = PHI ==> LENGTH c = 1 /\
        !x u. A /\ eval_one_phi s i = SOME (x,u) ==>
          ?v. eval_one_phi t (HD c) = SOME (x,v) /\ R x (SOME u) (SOME v))) xs cs ==>
    phi_prefix_length (FLAT cs) = phi_prefix_length xs /\
    DROP (phi_prefix_length xs) (FLAT cs) = FLAT (DROP (phi_prefix_length xs) cs) /\
    !p. A /\ eval_phis s xs = OK p /\ (!x. R x (lookup_var x s) (lookup_var x t)) ==>
      ?q. eval_phis t (FLAT cs) = OK q /\ !x. R x (lookup_var x p) (lookup_var x q)
Proof
  Induct >> simp[LIST_REL_CONS1, phi_prefix_length_def, eval_phis_def] >>
  rpt strip_tac >> rename1 `LIST_REL _ xs cs` >>
  first_x_assum drule >> strip_tac >>
  rename1 `EVERY _ c` >> Cases_on `c` >> gvs[] >>
  Cases_on `h.inst_opcode = PHI` >> gvs[phi_prefix_length_def, eval_phis_def] >>
  Cases_on `eval_one_phi s h` >> gvs[] >> PairCases_on `x` >> gvs[] >>
  Cases_on `eval_phis s xs` >> gvs[] >>
  rw[update_var_def, lookup_var_def, finite_mapTheory.FLOOKUP_UPDATE] >>
  fs[lookup_var_def]
QED

Triviality ao_chunk_append:
  !xs ys k ctx s.
    ao_cmp_exec_chunk k ctx (xs ++ ys) s =
    case ao_cmp_exec_chunk k ctx xs s of
      OK p => ao_cmp_exec_chunk k ctx ys p
    | r => r
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >>
  CASE_TAC >> simp[]
QED

Triviality ao_chunk_lookup_frame:
  !xs k ctx s t.
    ao_cmp_exec_chunk k ctx xs s = OK t /\
    EVERY (\i. ~MEM x i.inst_outputs) xs ==>
    lookup_var x t = lookup_var x s
Proof
  Induct >> simp[ao_cmp_exec_chunk_def] >> rpt gen_tac >>
  Cases_on `step_inst k ctx h s` >> simp[] >> strip_tac >>
  first_x_assum drule_all >> simp[lookup_var_def] >> strip_tac >>
  Cases_on `is_terminator h.inst_opcode` >>
  metis_tac[venomInstPropsTheory.step_preserves_non_output_vars, step_terminator_preserves_vars,
            lookup_var_def]
QED

Triviality ao_exec_suffix:
  !xs s.
    DROP s.vs_inst_idx b.bb_instructions = xs /\ xs <> [] /\ bb_well_formed b ==>
    exec_block k ctx b s =
    case ao_cmp_exec_chunk k ctx xs s of
      OK p => if p.vs_halted then Halt (p with vs_inst_idx := 0)
              else OK (p with vs_inst_idx := 0)
    | r => r
Proof
  Induct >- simp[] >>
  rpt strip_tac >>
  `LENGTH b.bb_instructions - s.vs_inst_idx = SUC (LENGTH xs)` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM “LENGTH : instruction list -> num”) >> simp[]) >>
  `s.vs_inst_idx < LENGTH b.bb_instructions` by decide_tac >>
  `EL s.vs_inst_idx b.bb_instructions = h` by (drule HD_DROP >> simp[]) >>
  `DROP (SUC s.vs_inst_idx) b.bb_instructions = xs` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM “DROP 1 : instruction list -> instruction list”) >>
     simp[rich_listTheory.DROP_DROP_T, arithmeticTheory.ADD1]) >>
  once_rewrite_tac[exec_block_def] >> simp[get_instruction_def, ao_cmp_exec_chunk_def] >>
  `is_terminator h.inst_opcode <=> xs = []` by
    (fs[bb_well_formed_def] >> Cases_on `xs`
     >- (`s.vs_inst_idx = PRE (LENGTH b.bb_instructions)` by (fs[] >> decide_tac) >>
         gvs[LAST_EL]) >>
     fs[] >> strip_tac >>
     qpat_x_assum `!i. _ ==> i = PRE _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     simp[] >> decide_tac) >>
  Cases_on `step_inst k ctx h s` >> simp[] >>
  Cases_on `xs` >> gvs[ao_cmp_exec_chunk_def] >>
  `v.vs_inst_idx = 0` by
    metis_tac[venomExecProofsTheory.is_terminator_not_invoke, step_inst_non_invoke,
              instIdxIndepTheory.terminator_OK_inst_idx_0] >>
  simp[venom_state_component_equality]
QED

Triviality ao_place_suffix:
  !xs cs s t.
    LIST_REL (ao_place ctx f0 s0 (ao_value_rel truthy flipped) b0) xs cs /\
    DROP s.vs_inst_idx b0.bb_instructions = xs /\ bb_well_formed b0 /\
    lookup_block s.vs_current_bb f0.fn_blocks = SOME b0 /\
    ao_source_prefix ctx f0 s0 n k F s /\ ao_same_frame s t /\
    (!x. MEM x (fn_ir_vars f0) ==>
         ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) ==>
    ((?e. ao_cmp_exec_chunk k ctx xs s = Error e) \/
     lift_result
       (\u v. ao_same_frame u v /\ !x. MEM x (fn_ir_vars f0) ==>
          ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v))
       (execution_equiv UNIV) (execution_equiv UNIV)
       (ao_cmp_exec_chunk k ctx xs s) (ao_cmp_exec_chunk k ctx (FLAT cs) t))
Proof
  Induct >> simp[LIST_REL_CONS1, ao_cmp_exec_chunk_def, lift_result_def] >> rpt strip_tac >>
  rename1 `ao_place _ _ _ _ b0 h c` >>
  `LENGTH b0.bb_instructions - s.vs_inst_idx = SUC (LENGTH xs)` by
    (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM “LENGTH : instruction list -> num”) >> simp[]) >>
  `s.vs_inst_idx < LENGTH b0.bb_instructions` by decide_tac >>
  `EL s.vs_inst_idx b0.bb_instructions = h` by (drule HD_DROP >> simp[]) >>
  `get_instruction b0 s.vs_inst_idx = SOME h` by simp[get_instruction_def] >>
  qpat_x_assum `EL _ _ = h` kall_tac >>
  simp[ao_chunk_append] >>
  Cases_on `step_inst k ctx h s` >> simp[] >>
  `lift_result
    (\u v. ao_same_frame u v /\ !x. MEM x h.inst_outputs ==>
       ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v))
    (execution_equiv UNIV) (execution_equiv UNIV)
    (step_inst k ctx h s) (ao_cmp_exec_chunk k ctx c t)` by
    (fs[ao_place_def] >> metis_tac[exec_result_distinct]) >>
  Cases_on `ao_cmp_exec_chunk k ctx c t` >> gvs[lift_result_def] >>
  `(!x. MEM x (fn_ir_vars f0) ==>
      ao_value_rel truthy flipped x (lookup_var x v) (lookup_var x v'))` by
    (rpt strip_tac >> Cases_on `MEM x h.inst_outputs` >> simp[] >>
     `lookup_var x v = lookup_var x s` by
       (Cases_on `is_terminator h.inst_opcode` >>
        metis_tac[venomInstPropsTheory.step_preserves_non_output_vars,
                  step_terminator_preserves_vars, lookup_var_def]) >>
     `lookup_var x v' = lookup_var x t` by
       (irule ao_chunk_lookup_frame >> simp[EVERY_MEM] >> fs[ao_place_def] >> metis_tac[]) >>
     simp[]) >>
  `ao_same_frame (v with vs_inst_idx := SUC s.vs_inst_idx) v'` by
    fs[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
  fs[lookup_var_def] >>
  Cases_on `xs = []` >- gvs[ao_cmp_exec_chunk_def, lift_result_def, lookup_var_def] >>
  `~is_terminator h.inst_opcode` by
    (fs[bb_well_formed_def, get_instruction_def] >> strip_tac >>
     qpat_x_assum `!i. _ ==> i = PRE _` (qspec_then `s.vs_inst_idx` mp_tac) >>
     `LENGTH xs <> 0` by simp[] >> simp[] >> decide_tac) >>
  first_x_assum (qspecl_then [`t'`,`v with vs_inst_idx := SUC s.vs_inst_idx`,`v'`] mp_tac) >>
  simp[lookup_var_def] >> disch_then irule >>
  conj_tac >- (qpat_assum `DROP _ _ = _` (mp_tac o AP_TERM “DROP 1 : instruction list -> instruction list”) >>
             simp[rich_listTheory.DROP_DROP_T, arithmeticTheory.ADD1]) >>
  metis_tac[venomInstPropsTheory.step_preserves_control_flow, ao_source_prefix_rules]
QED

Theorem ao_place_inv_block_step:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
  lookup_block s.vs_current_bb f0.fn_blocks = SOME b0 /\
  lookup_block s.vs_current_bb g.fn_blocks = SOME b /\
  ao_source_prefix ctx f0 s0 n (SUC k) T s /\
  ao_same_frame s t /\
  (!x. MEM x (fn_ir_vars f0) ==>
     ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) ==>
  phi_prefix_length b.bb_instructions = phi_prefix_length b0.bb_instructions /\
  (!p. eval_phis s b0.bb_instructions = OK p ==>
     ?q. eval_phis t b.bb_instructions = OK q /\
         ao_same_frame p q /\
         !x. MEM x (fn_ir_vars f0) ==>
           ao_value_rel truthy flipped x (lookup_var x p) (lookup_var x q)) /\
  ((?e. run_block k ctx b0 s = Error e) \/
   lift_result
     (\u v. ao_source_prefix ctx f0 s0 n k T u /\
            ao_same_frame u v /\
            !x. MEM x (fn_ir_vars f0) ==>
              ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v))
     (execution_equiv UNIV) (execution_equiv UNIV)
     (run_block k ctx b0 s) (run_block k ctx b t))
Proof
  strip_tac >>
  `bb_well_formed b0 /\ bb_well_formed b` by
    metis_tac[ao_place_inv_wf, wf_function_def, lookup_block_MEM] >>
  qabbrev_tac `V = ao_value_rel truthy flipped` >>
  `?cs. b.bb_instructions = FLAT cs /\ LIST_REL (ao_place ctx f0 s0 V b0) b0.bb_instructions cs` by
    (mp_tac (Q.SPECL [`f0.fn_blocks`,`g.fn_blocks`] (Q.INST [`label` |-> `s.vs_current_bb`,
       `R` |-> `\d e. ?cs. e.bb_instructions = FLAT cs /\ LIST_REL (ao_place ctx f0 s0 V d) d.bb_instructions cs`] ao_lookup_paired)) >>
     simp[LIST_REL_CONJ] >> fs[ao_place_inv_def, ao_fold_shape_def, Abbr `V`] >>
     disch_then irule >> fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  mp_tac (Q.SPECL [`b0.bb_instructions`,`cs`] (Q.INST [`A` |-> `?p. eval_phis s b0.bb_instructions = OK p`,
     `R` |-> `\x u v. MEM x (fn_ir_vars f0) ==> V x u v`] ao_phi_chunks)) >>
  impl_tac >- (irule LIST_REL_mono >> goal_assum (drule_at Any) >>
    fs[ao_place_def] >> rpt strip_tac >> metis_tac[MEM]) >>
  strip_tac >> conj_tac >- fs[] >>
  `(!p. eval_phis s b0.bb_instructions = OK p ==> ?q. eval_phis t b.bb_instructions = OK q /\
     ao_same_frame p q /\ !x. MEM x (fn_ir_vars f0) ==> V x (lookup_var x p) (lookup_var x q))` by
    (rpt strip_tac >> qpat_x_assum `!p. _ ==> ?q. eval_phis _ _ = _ /\ _`
       (qspec_then `p` mp_tac) >> impl_tac >- metis_tac[] >>
     rpt strip_tac >> qexists_tac `q` >> simp[] >>
     imp_res_tac venomExecProofsTheory.eval_phis_only_updates_vs_vars >>
     qpat_assum `p = _` (fn th => once_rewrite_tac[th]) >>
     qpat_assum `q = _` (fn th => once_rewrite_tac[th]) >>
     fs[ao_same_frame_def, state_equiv_def, execution_equiv_def, lookup_var_def]) >>
  conj_tac >- fs[Abbr `V`] >>
  qspecl_then [`s`,`b0.bb_instructions`] strip_assume_tac eval_phis_ok_or_error_defs >>
  simp[run_block_def] >>
  first_x_assum drule >> strip_tac >>
  `eval_phis t (FLAT cs) = OK q` by metis_tac[] >> simp[] >>
  imp_res_tac ao_source_prefix_phi_handoff >>
  qmatch_goalsub_abbrev_tac `exec_block k ctx b0 u` >>
  qmatch_goalsub_abbrev_tac `exec_block k ctx b v` >>
  `DROP u.vs_inst_idx b0.bb_instructions <> [] /\ DROP v.vs_inst_idx b.bb_instructions <> []` by
    (simp[Abbr `u`, Abbr `v`] >> metis_tac[venomExecProofsTheory.phi_prefix_length_lt_wf, arithmeticTheory.NOT_LESS_EQUAL]) >>
  qabbrev_tac `inst_tail = DROP u.vs_inst_idx b0.bb_instructions` >>
  qabbrev_tac `chunk_tail = DROP u.vs_inst_idx cs` >>
  `DROP v.vs_inst_idx b.bb_instructions = FLAT chunk_tail` by
    fs[Abbr `chunk_tail`, Abbr `u`, Abbr `v`] >>
  qspecl_then [`inst_tail`,`chunk_tail`,`u`,`v`] mp_tac (Q.INST [`n` |-> `n`] ao_place_suffix) >>
  impl_tac >-
    (simp[Abbr `V`, Abbr `inst_tail`, Abbr `chunk_tail`, LIST_REL_DROP] >>
     simp[Abbr `u`, Abbr `v`, lookup_var_def] >>
     fs[lookup_var_def, ao_same_frame_def, state_equiv_def, execution_equiv_def]) >>
  disch_then assume_tac >>
  `!p. exec_block k ctx b0 u = OK p ==> ao_source_prefix ctx f0 s0 n k T p` by
    metis_tac[ao_exec_block_prefix] >>
  qspecl_then [`inst_tail`,`u`] mp_tac (Q.INST [`b` |-> `b0`] ao_exec_suffix) >>
  impl_tac >- fs[Abbr `inst_tail`] >> strip_tac >>
  qspecl_then [`FLAT chunk_tail`,`v`] mp_tac ao_exec_suffix >>
  impl_tac >- metis_tac[] >>
  disch_then (fn th => once_rewrite_tac[th]) >>
  qpat_assum `exec_block k ctx b0 u = _` (fn th => once_rewrite_tac[th]) >>
  Cases_on `ao_cmp_exec_chunk k ctx inst_tail u` >>
  Cases_on `ao_cmp_exec_chunk k ctx (FLAT chunk_tail) v` >>
  fs[lift_result_def] >>
  `v'.vs_halted = v''.vs_halted` by fs[ao_same_frame_def, state_equiv_def, execution_equiv_def] >>
  Cases_on `v'.vs_halted` >>
  fs[lift_result_def, ao_same_frame_def, state_equiv_def, execution_equiv_def, lookup_var_def, Abbr `V`]
QED

Triviality ao_place_run_from:
  !fuel s t.
    wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
    ao_place_inv ctx f0 s0 truthy flipped rest g supply /\
    ao_source_prefix ctx f0 s0 n fuel T s /\ ao_same_frame s t /\
    (!x. MEM x (fn_ir_vars f0) ==>
       ao_value_rel truthy flipped x (lookup_var x s) (lookup_var x t)) ==>
    (?e. run_blocks fuel ctx f0 s = Error e) \/
    lift_result R (execution_equiv UNIV) (execution_equiv UNIV)
      (run_blocks fuel ctx f0 s) (run_blocks fuel ctx g t)
Proof
  Induct >- simp[Once run_blocks_def] >>
  rpt gen_tac >> strip_tac >>
  once_rewrite_tac[run_blocks_unfold] >>
  Cases_on `lookup_block s.vs_current_bb f0.fn_blocks` >> simp[] >>
  rename1 `lookup_block s.vs_current_bb _ = SOME b0` >>
  `t.vs_current_bb = s.vs_current_bb` by fs[ao_same_frame_def, state_equiv_def] >>
  `?b. lookup_block s.vs_current_bb g.fn_blocks = SOME b` by
    (mp_tac (Q.SPECL [`f0.fn_blocks`,`g.fn_blocks`]
       (Q.INST [`label` |-> `s.vs_current_bb`, `R` |-> `\b c. T`] ao_lookup_paired)) >>
     impl_tac >-
       (irule LIST_REL_mono >> qexists_tac `\d e. e.bb_label = d.bb_label` >>
        fs[ao_place_inv_def, ao_fold_shape_def] >> metis_tac[]) >>
     Cases_on `lookup_block s.vs_current_bb g.fn_blocks` >> simp[]) >>
  simp[] >>
  `(?e. run_block fuel ctx b0 s = Error e) \/
    lift_result
      (\u v. ao_source_prefix ctx f0 s0 n fuel T u /\ ao_same_frame u v /\
             !x. MEM x (fn_ir_vars f0) ==>
               ao_value_rel truthy flipped x (lookup_var x u) (lookup_var x v))
      (execution_equiv UNIV) (execution_equiv UNIV)
      (run_block fuel ctx b0 s) (run_block fuel ctx b t)` by
    metis_tac[ao_place_inv_block_step] >>
  Cases_on `run_block fuel ctx b0 s` >>
  Cases_on `run_block fuel ctx b t` >>
  fs[lift_result_def] >>
  metis_tac[venomExecPropsTheory.run_block_OK_not_halted]
QED

(* The run of the function carried against f0's, at any point of the fold; the
   end run is rest = [].  supply0 is the supply the fold starts from.  The
   relation at OK is the one of ao_transform_function_correct; run_blocks
   never ends there. *)
Theorem ao_place_inv_run:
  wf_function f0 /\ wf_ssa f0 /\ fn_inst_wf f0 /\ all_reachable f0 /\
  ao_place_inv ctx f0 s0 {} {} (ao_places f0) f0 supply0 /\
  ao_place_inv ctx f0 s0 truthy flipped rest g supply ==>
  (?e. run_blocks fuel ctx f0 s0 = Error e) \/
  lift_result
    (state_equiv (set supply.irs_used_vars DIFF set supply0.irs_used_vars))
    (execution_equiv UNIV) (execution_equiv UNIV)
    (run_blocks fuel ctx f0 s0) (run_blocks fuel ctx g s0)
Proof
  strip_tac >>
  qspecl_then [`fuel`,`s0`,`s0`] mp_tac (Q.INST
    [`n` |-> `fuel`, `s0` |-> `s0`, `truthy` |-> `truthy`, `flipped` |-> `flipped`,
     `rest` |-> `rest`, `supply` |-> `supply`,
     `R` |-> `state_equiv (set supply.irs_used_vars DIFF set supply0.irs_used_vars)`]
    ao_place_run_from) >>
  simp[ao_source_prefix_rules, ao_same_frame_def, stateEquivProofsTheory.state_equiv_refl,
       ao_value_rel_def] >>
  impl_tac >-
    (rpt strip_tac >>
     `lookup_var x s0 = NONE` by
       (fs[ao_place_inv_def, ao_fold_shape_def] >> metis_tac[]) >>
     simp[]) >>
  simp[]
QED
