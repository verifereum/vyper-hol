Theory cfgNormSupplyScan
Ancestors
  cfgNormDefs venomExecProofs list

Theorem find_and_split_supply_induct:
  (!s fn. P s fn s fn F []) /\
  (!s fn pred target mid t out u changed rels.
    MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
    insert_split_supply s fn pred target = (mid,t) /\
    P t mid u out changed rels ==>
    P s fn u out T rels /\
    P s fn u out T ((target.bb_label,(LAST mid.fn_blocks).bb_label)::rels)) ==>
  !bbs snapshot fn s out changed rels u.
    find_and_split_supply snapshot fn s bbs = SOME (out,changed,rels,u) ==>
    P s fn u out changed rels
Proof
  strip_tac >> Induct >> simp[find_and_split_supply_def] >>
  rpt strip_tac >> gvs[AllCaseEqs()] >>
  qpat_x_assum `!snapshot fn s out changed rels u.
    find_and_split_supply snapshot fn s bbs = _ ==> _`
    (drule_then assume_tac)
  >- first_assum ACCEPT_TAC
  >- first_assum ACCEPT_TAC >>
  imp_res_tac lookup_block_MEM >>
  qpat_x_assum `!s fn pred target mid t out u changed rels.
    MEM pred fn.fn_blocks /\ MEM target fn.fn_blocks /\
    insert_split_supply s fn pred target = _ /\ _ ==> _`
    (drule_all_then strip_assume_tac) >>
  imp_res_tac lookup_block_label >> fs[]
QED
