Theory o2ReadWindowMerge
Ancestors
  o2DecodeAnchor simplifyCfgDefs cfgTransform venomInst list arithmetic

Theorem merge_decode_path_window:
  no_phis b /\
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (FRONT a.bb_instructions) ++
     MAP (decode_path_inst (SOME a.bb_label)) b.bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m) ==>
  decode_path_window
    (pre ++ MAP (decode_path_inst pred) (merge_blocks a b).bb_instructions)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + k)
    (LENGTH pre + LENGTH (FRONT a.bb_instructions) + m)
Proof
  simp[merge_blocks_def, no_phis_def, MAP_APPEND] >>
  strip_tac >>
  `!p. MAP (decode_path_inst p) b.bb_instructions = b.bb_instructions` by
    (gen_tac >>
     `MAP (decode_path_inst p) b.bb_instructions = MAP I b.bb_instructions`
       suffices_by simp[] >>
     fs[MAP_EQ_f, EVERY_MEM, decode_path_inst_def]) >>
  fs[]
QED
