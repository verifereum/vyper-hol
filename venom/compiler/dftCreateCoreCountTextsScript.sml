Theory dftCreateCoreCountTexts
Ancestors
  dftGasAheadDefs dftGasFromListTraceDefs dftGasOracleDefs venomEffects venomWf
  venomExecSemantics venomInst venomState alist list

val gas_ahead_agree_upto_text = ``
  \orc p d fn t n.
    !bb m.
      lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
      t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
      (EL m bb.bb_instructions).inst_opcode = GAS /\
      EVERY (\i. i.inst_opcode <> INVOKE)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
      LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
        (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <= n ==>
      orc (p, d, (EL m bb.bb_instructions).inst_id) =
      case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                   (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
                t.vs_gas_readings of
        [] => 0w
      | r :: _ => r
``;

val window_gas_next_upto = ``
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  bb.bb_instructions = front ++ i::rest /\ s.vs_inst_idx = LENGTH front /\
  i.inst_opcode <> INVOKE /\ Eff_MEMORY NOTIN write_effects i.inst_opcode /\
  (MEM i.inst_opcode [CREATE; CREATE2] ==> 0 < n) /\
  gas_ahead_agree_upto orc p d fn s n /\
  u.vs_current_bb = s.vs_current_bb /\ u.vs_inst_idx = SUC s.vs_inst_idx /\
  u.vs_gas_readings = (if i.inst_opcode = GAS then DROP 1 s.vs_gas_readings
                       else s.vs_gas_readings) ==>
  gas_ahead_agree_upto orc p d fn u
    (n - LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2]) [i]))
``;

val root_trace_walk = ``
  R = dftGasFromListTraceDefs$trace_blocks [] 0 N C8 root_tf root_entry /\
  EVERY (\g. EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions))
                   g.fn_blocks) C8.ctx_functions /\
  EVERY (\b. ALL_DISTINCT (MAP (\x. x.inst_id) b.bb_instructions)) root_tf.fn_blocks /\
  h < LENGTH R /\ EL h R = ((a,e,inst.inst_id),fn,inst,t) /\
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\ bb_well_formed bt /\
  t.vs_inst_idx + q < LENGTH bt.bb_instructions /\
  EVERY (\x. x.inst_opcode <> INVOKE)
    (TAKE q (DROP t.vs_inst_idx bt.bb_instructions)) /\
  h + q < LENGTH R ==>
  ?v. EL (h + q) R =
        ((a,e,(EL (t.vs_inst_idx + q) bt.bb_instructions).inst_id),fn,
         EL (t.vs_inst_idx + q) bt.bb_instructions,v) /\
      v.vs_gas_readings =
        DROP (LENGTH (FILTER (\x. x.inst_opcode = GAS)
                (TAKE q (DROP t.vs_inst_idx bt.bb_instructions))))
             t.vs_gas_readings /\
      (EVERY (\x. Eff_MEMORY NOTIN write_effects x.inst_opcode)
         (TAKE q (DROP t.vs_inst_idx bt.bb_instructions)) ==>
       LENGTH v.vs_requests <=
         LENGTH t.vs_requests +
         LENGTH (FILTER (\x. MEM x.inst_opcode [CREATE; CREATE2])
           (TAKE q (DROP t.vs_inst_idx bt.bb_instructions))))
``;

val count_supplier = ``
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
  lookup_block t.vs_current_bb fn.fn_blocks = SOME bt /\ bb_well_formed bt /\
  LENGTH t.vs_requests <= k /\
  k < LENGTH (SND (SND (SND (EL j R)))).vs_requests ==>
  !bb m.
    lookup_block t.vs_current_bb fn.fn_blocks = SOME bb /\
    t.vs_inst_idx <= m /\ m < LENGTH bb.bb_instructions /\
    (EL m bb.bb_instructions).inst_opcode = GAS /\
    EVERY (\i. i.inst_opcode <> INVOKE)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    EVERY (\i. Eff_MEMORY NOTIN write_effects i.inst_opcode)
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions)) /\
    LENGTH (FILTER (\i. MEM i.inst_opcode [CREATE; CREATE2])
      (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))) <=
      k - LENGTH t.vs_requests ==>
    orc (a, e, (EL m bb.bb_instructions).inst_id) =
    case DROP (LENGTH (FILTER (\i. i.inst_opcode = GAS)
                 (TAKE (m - t.vs_inst_idx) (DROP t.vs_inst_idx bb.bb_instructions))))
              t.vs_gas_readings of
      [] => 0w
    | r :: _ => r
``;

fun with_upto statement =
  case List.filter (fn v => fst (dest_var v) = "gas_ahead_agree_upto") (free_vars statement) of
      [v] =>
        let val theta = match_type (type_of v) (type_of gas_ahead_agree_upto_text)
        in subst [inst theta v |-> gas_ahead_agree_upto_text] (inst theta statement) end
    | _ => raise Fail "Expected one gas_ahead_agree_upto";

val () = List.app (fn statement =>
  if type_of statement = bool then () else raise Fail "Expected a proposition")
  [with_upto window_gas_next_upto, root_trace_walk, count_supplier];

val () =
  let
    val supplier_vars = free_vars count_supplier
    fun supplier_var name = valOf (List.find (fn v => fst (dest_var v) = name) supplier_vars)
    val instance = list_mk_icomb (gas_ahead_agree_upto_text,
      map supplier_var ["orc", "a", "e", "fn", "t"] @
      [``k - LENGTH (t:venom_state).vs_requests``])
  in
    if aconv (rhs (concl (LIST_BETA_CONV instance))) (snd (dest_imp count_supplier))
    then () else raise Fail "Supplier conclusion is not the count form at k - LENGTH t.vs_requests"
  end;
