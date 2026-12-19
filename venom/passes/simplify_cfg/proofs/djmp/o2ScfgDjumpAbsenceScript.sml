Theory o2ScfgDjumpAbsence
Ancestors
  o2ScfgDjumpInvariantDefs venomInst venomExecProofs list pred_set

Theorem scfg_djmp_inv_of_no_djmp:
  (!bb. MEM bb fn.fn_blocks /\ bb.bb_instructions <> [] ==>
        (LAST bb.bb_instructions).inst_opcode <> DJMP) ==>
  scfg_djmp_inv local fn
Proof
  strip_tac >>
  `!d bb. ~is_djmp_block fn d bb` by
    (simp[is_djmp_block_def] >> metis_tac[lookup_block_MEM]) >>
  pure_rewrite_tac[scfg_djmp_inv_def] >>
  conj_tac >- simp[] >>
  qexists_tac `{}` >> simp[]
QED
