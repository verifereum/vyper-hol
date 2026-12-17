Theory dftCreateCoreUptoDefText
Ancestors
  dftGasAheadDefs

val gas_ahead_agree_upto_def_text = ``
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

val gas_ahead_agree_upto_bridge_text = ``
  !orc p d fn t n.
    gas_ahead_agree orc p d fn t ==> gas_ahead_agree_upto orc p d fn t n
``;

val (upto_params, upto_body) = strip_abs gas_ahead_agree_upto_def_text;

val () =
  let
    val frozen_inst = PART_MATCH lhs (SPEC_ALL gas_ahead_agree_def)
      (list_mk_icomb (prim_mk_const {Thy = "dftGasAheadDefs", Name = "gas_ahead_agree"},
                      List.take (upto_params, 5)))
    val (frozen_ante, frozen_concl) = dest_imp (snd (strip_forall (rhs (concl frozen_inst))))
    val (upto_ante, upto_concl) = dest_imp (snd (strip_forall upto_body))
    val frozen_conjs = strip_conj frozen_ante
    val upto_conjs = strip_conj upto_ante
  in
    if type_of upto_body = bool andalso
       type_of (last upto_params) = ``:num`` andalso
       length upto_conjs = length frozen_conjs + 2 andalso
       ListPair.allEq (uncurry aconv) (frozen_conjs, List.take (upto_conjs, length frozen_conjs)) andalso
       aconv frozen_concl upto_concl
    then () else raise Fail "Count form is not the frozen body plus two conjuncts"
  end;

val () =
  let
    val bridge_vars = free_vars gas_ahead_agree_upto_bridge_text
    val upto_var = valOf (List.find (fn v => fst (dest_var v) = "gas_ahead_agree_upto") bridge_vars)
    val theta = match_type (type_of upto_var) (type_of gas_ahead_agree_upto_def_text)
    val bridge = subst [inst theta upto_var |-> gas_ahead_agree_upto_def_text]
                       (inst theta gas_ahead_agree_upto_bridge_text)
  in
    if length bridge_vars = 1 andalso type_of bridge = bool then ()
    else raise Fail "Bridge text does not typecheck against the count form"
  end;
