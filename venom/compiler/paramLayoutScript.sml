Theory paramLayout
Ancestors
  callLayoutDefs venomInst list

Definition param_layout_ok_def:
  param_layout_ok fn <=>
    case fn.fn_blocks of
      [] => F
    | entry::rest =>
        canonical_entry_params_from 0
          (FILTER (\i. is_param_opcode i.inst_opcode) entry.bb_instructions) /\
        no_param_insts
          (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA)
             entry.bb_instructions) /\
        EVERY (\bb. no_param_insts bb.bb_instructions) rest
End

Theorem canonical_param_prefix_param_layout_ok:
  !fn. canonical_param_prefix fn ==> param_layout_ok fn
Proof
  gen_tac >> Cases_on `fn.fn_blocks` >>
  simp[canonical_param_prefix_def, param_layout_ok_def] >> strip_tac >>
  rename1 `fn.fn_blocks = entry::rest` >>
  drule_then (qx_choosel_then [`users`, `fmp`, `retpc`, `body`]
    (map_every assume_tac o CONJUNCTS)) canonical_entry_params_from_sound >>
  `EVERY (\i. is_param_opcode i.inst_opcode) (users ++ fmp ++ retpc)` by
    (simp[EVERY_MEM, MEM_APPEND, is_param_opcode_iff] >>
     fs[EVERY_MEM] >> metis_tac[]) >>
  `canonical_entry_params_from 0 (users ++ fmp ++ retpc)` by
    (mp_tac (Q.SPECL [`0`, `users`, `fmp`, `retpc`, `[]`]
       canonical_entry_params_from_complete) >> simp[no_param_insts_def]) >>
  qabbrev_tac `pre = users ++ fmp ++ retpc` >>
  `FILTER (\i. is_param_opcode i.inst_opcode) pre = pre` by
    simp[FILTER_EQ_ID] >>
  `FILTER (\i. is_param_opcode i.inst_opcode) body = []` by
    fs[FILTER_EQ_NIL, no_param_insts_def] >>
  `EVERY (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) pre` by
    (fs[EVERY_MEM, is_param_opcode_iff] >> rpt strip_tac >> res_tac >> gvs[]) >>
  `no_param_insts
     (dropWhile (\i. i.inst_opcode <> INVOKE /\ i.inst_opcode <> DALLOCA) body)` by
    (fs[no_param_insts_def, EVERY_MEM] >> metis_tac[MEM_dropWhile_IMP]) >>
  `entry.bb_instructions = pre ++ body` by
    fs[Abbr`pre`, APPEND_ASSOC] >>
  simp[FILTER_APPEND_DISTRIB, dropWhile_APPEND_EVERY]
QED
