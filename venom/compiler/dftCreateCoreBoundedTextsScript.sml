Theory dftCreateCoreBoundedTexts
Ancestors
  dftGasAheadDefs dftGasFromListTraceDefs dftGasOracleDefs
  venomExecSemantics venomInst venomState alist list

val gas_ahead_agree_upto = ``
  \orc p d fn t j.
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\ m < j /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
``;

val recording_arm_supplier = ``
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  j < LENGTH R /\
  obs = dftGasFromListTraceDefs$trace_gas (TAKE j R) /\
  root_entry.vs_gas_readings = MAP SND obs ++ unused /\
  ALL_DISTINCT (MAP FST obs) /\
  orc = (\key. case ALOOKUP (obs ++ filling) key of NONE => 0w | SOME w => w) /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < j /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\
  t.vs_inst_idx <= jc /\ jc < LENGTH bt.bb_instructions /\
  h <= h' /\ h' <= j /\
  EL h' R = ((a,e,(EL jc bt.bb_instructions).inst_id),fn,EL jc bt.bb_instructions,u') ==>
  !bb m.
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\ m < jc /\
    (EL m bb.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) ==>
    orc (a, e, (EL m bb.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r
``;

val trace_block_walk = ``
  !p d fuel C fn bb s k q n g i u.
    ALL_DISTINCT (MAP (\x. x.inst_id) bb.bb_instructions) /\
    s.vs_inst_idx <= k /\ k < LENGTH bb.bb_instructions /\
    q < LENGTH (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) /\
    EL q (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) =
      ((p,d,(EL k bb.bb_instructions).inst_id),g,i,u) /\
    n <= k - s.vs_inst_idx /\
    EVERY (\x. x.inst_opcode <> INVOKE)
      (TAKE n (DROP s.vs_inst_idx bb.bb_instructions)) ==>
    n <= q /\ (n < k - s.vs_inst_idx ==> n < q) /\
    ?v. EL n (dftGasFromListTraceDefs$trace_block p d fuel C fn bb s) =
          ((p,d,(EL (s.vs_inst_idx + n) bb.bb_instructions).inst_id),fn,
           EL (s.vs_inst_idx + n) bb.bb_instructions,v) /\
        v.vs_gas_readings =
          DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                  (TAKE n (DROP s.vs_inst_idx bb.bb_instructions))))
               s.vs_gas_readings
``;

val visit_readings_follow_obs = ``
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  obs = dftGasFromListTraceDefs$trace_gas (TAKE j R) /\
  root_entry.vs_gas_readings = MAP SND obs ++ unused /\
  n <= j /\ n < LENGTH R ==>
  (SND (SND (SND (EL n R)))).vs_gas_readings =
    MAP SND (DROP (LENGTH (dftGasFromListTraceDefs$trace_gas (TAKE n R))) obs) ++
    unused
``;

val root_trace_block_walk = ``
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < LENGTH R /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\
  t.vs_inst_idx <= k /\ k < LENGTH bt.bb_instructions /\
  h <= h' /\ h' < LENGTH R /\
  EL h' R = ((a,e,(EL k bt.bb_instructions).inst_id),g,i,u) /\
  n <= k - t.vs_inst_idx /\
  EVERY (\x. x.inst_opcode <> INVOKE)
    (TAKE n (DROP t.vs_inst_idx bt.bb_instructions)) ==>
  h + n <= h' /\ (n < k - t.vs_inst_idx ==> h + n < h') /\
  ?v. EL (h + n) R =
        ((a,e,(EL (t.vs_inst_idx + n) bt.bb_instructions).inst_id),fn,
         EL (t.vs_inst_idx + n) bt.bb_instructions,v) /\
      v.vs_gas_readings =
        DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                (TAKE n (DROP t.vs_inst_idx bt.bb_instructions))))
             t.vs_gas_readings
``;

val () = List.app (fn statement =>
  if type_of statement = bool then () else raise Fail "Expected a proposition")
  [recording_arm_supplier, trace_block_walk, visit_readings_follow_obs,
   root_trace_block_walk];

val (bounded_params, bounded_body) = strip_abs gas_ahead_agree_upto;

val () =
  let
    val frozen_ty = type_of (fst (strip_comb (lhs (concl (SPEC_ALL gas_ahead_agree_def)))))
    val bounded_ty = list_mk_fun (map type_of (butlast bounded_params), bool)
  in
    if type_of bounded_body = bool andalso
       type_of (last bounded_params) = ``:num`` andalso
       can (match_type frozen_ty) bounded_ty andalso
       can (match_type bounded_ty) frozen_ty
    then () else raise Fail "Bounded definition does not extend gas_ahead_agree"
  end;

val () =
  let
    val supplier_vars = free_vars recording_arm_supplier
    fun supplier_var name = valOf (List.find (fn v => fst (dest_var v) = name) supplier_vars)
    val instance = list_mk_icomb (gas_ahead_agree_upto,
      map supplier_var ["orc", "a", "e", "fn", "t", "jc"])
  in
    if aconv (rhs (concl (LIST_BETA_CONV instance)))
             (snd (dest_imp recording_arm_supplier))
    then () else raise Fail "Supplier conclusion is not the bounded premise"
  end;
