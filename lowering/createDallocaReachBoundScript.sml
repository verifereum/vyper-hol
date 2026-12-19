Theory createDallocaReachBound
Ancestors
  bodyFullIfExpReach[qualified] contextCodegenRelProps[qualified]
  contextRawReachable unitTransformDefs venomLayout venomExecSemantics
  fragGasOriginPtr venomInst venomState words

Theorem create_dalloca_cut_bound_no_phi:
  (!b. MEM b func.fn_blocks ==> phi_prefix_length b.bb_instructions = 0) /\
  MEM func ctx.ctx_functions /\
  gas_origin_ptr_path F (D,lo,explicit,ctx,func,PG) (s0,G0,tn0) marks (OK s,G,tn) /\
  (!fn i u. frag_reachable ctx func s0 fn i u ==> dalloca_fmp_headroom i u) /\
  lookup_block s.vs_current_bb func.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\
  inst.inst_opcode = DALLOCA /\
  venomLayout$ceil32 n <= 2 ** 255 + 2 ** 64 ==>
  w2n s.vs_fmp + venomLayout$ceil32 n < dimword (:256)
Proof
  strip_tac >>
  `frag_reachable ctx func s func inst s` by
    (irule contextRawReachableTheory.frag_reachable_start >>
     drule_all contextCodegenRelPropsTheory.lookup_instruction_active >> simp[]) >>
  `dalloca_fmp_headroom inst s` by
    (qpat_assum `gas_origin_ptr_path F _ _ _ (OK s,G,tn)`
       (mp_then (Pat `gas_origin_ptr_path _ _ _ _ _`) mp_tac
         bodyFullIfExpReachTheory.gas_origin_ptr_path_dalloca_fmp_headroom) >>
     disch_then (qspecl_then [`func`,`inst`,`s`] mp_tac) >> simp[] >>
     disch_then irule >> first_assum ACCEPT_TAC) >>
  qpat_x_assum `dalloca_fmp_headroom inst s` mp_tac >>
  qpat_x_assum `venomLayout$ceil32 n <= _` mp_tac >>
  simp[dalloca_fmp_headroom_def,arithmeticTheory.MAX_DEF] >>
  rw[] >> decide_tac
QED
