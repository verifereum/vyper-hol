(* A block segment records the rewritten source instruction and the copies
   executed immediately before it.  PHI copies themselves belong to the
   predecessor segment, not to the singleton PHI segment. *)
Theory singleUseExpansionBlockSegments
Ancestors
  singleUseExpansionSupplyProofs singleUseExpansionOperandSyntax
  venomExecSemantics venomWf list rich_list

Definition sue_block_seg_rel_def:
  sue_block_seg_rel dfg s fn' inst seg <=>
    if inst.inst_opcode = PHI then
      ?ops. seg = [inst with inst_operands := ops] /\
        LIST_REL (\op nop. nop = op \/
          ?v. nop = Var v /\ ~MEM v s.irs_used_vars)
          inst.inst_operands ops /\
        (phi_well_formed inst.inst_operands ==>
         phi_well_formed ops /\
         LIST_REL (\(l,w) (l',v). l' = l /\
           (v = w \/
            ?sbb a. lookup_block l fn'.fn_blocks = SOME sbb /\
              MEM a (FRONT sbb.bb_instructions) /\
              a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\
              a.inst_outputs = [v]))
           (phi_pairs inst.inst_operands) (phi_pairs ops))
    else
      ?si sj out cps1 cps2.
        sue_supply_extends s si /\
        sue_expand_inst_supply dfg si inst = (out,sj) /\
        seg = cps1 ++ FRONT out ++ cps2 ++ [LAST out] /\
        (cps1 ++ cps2 <> [] ==> is_terminator inst.inst_opcode) /\
        EVERY (\a. a.inst_opcode = ASSIGN /\
          ?w v. a.inst_operands = [Var w] /\ a.inst_outputs = [v] /\
                ~MEM v s.irs_used_vars) (cps1 ++ cps2)
End

Theorem sue_block_seg_phi:
  sue_block_seg_rel dfg s fn' inst seg /\ inst.inst_opcode = PHI ==>
  ?ops. seg = [inst with inst_operands := ops] /\
    LIST_REL (\op nop. nop = op \/
      ?v. nop = Var v /\ ~MEM v s.irs_used_vars) inst.inst_operands ops /\
    (phi_well_formed inst.inst_operands ==>
     phi_well_formed ops /\
     LIST_REL (\(l,w) (l',v). l' = l /\
       (v = w \/
        ?sbb a. lookup_block l fn'.fn_blocks = SOME sbb /\
          MEM a (FRONT sbb.bb_instructions) /\
          a.inst_opcode = ASSIGN /\ a.inst_operands = [Var w] /\
          a.inst_outputs = [v]))
       (phi_pairs inst.inst_operands) (phi_pairs ops))
Proof
  strip_tac >> fs[sue_block_seg_rel_def] >>
  qexists `ops` >> simp[]
QED

Theorem sue_block_seg_prefix[local]:
  sue_block_seg_rel dfg s fn' inst seg ==>
  ?pre ops. seg = pre ++ [inst with inst_operands := ops] /\
    EVERY (\a. a.inst_opcode = ASSIGN /\
      LENGTH a.inst_operands = 1 /\ LENGTH a.inst_outputs = 1) pre
Proof
  Cases_on `inst.inst_opcode = PHI` >> simp[sue_block_seg_rel_def]
  >- (strip_tac >> qexistsl [`[]`, `ops`] >> simp[]) >>
  strip_tac >> drule sue_expand_inst_supply_syntax >> strip_tac >>
  rename1 `out = pre ++ [inst with inst_operands := ops]` >>
  qexistsl [`cps1 ++ pre ++ cps2`, `ops`] >>
  fs[FRONT_APPEND, LAST_APPEND, EVERY_APPEND, EVERY_MEM] >>
  rpt strip_tac >> first_x_assum drule >> strip_tac >> simp[]
QED

Theorem sue_block_seg_shape:
  sue_block_seg_rel dfg s fn' inst seg ==>
  seg <> [] /\
  (LAST seg).inst_opcode = inst.inst_opcode /\
  (LAST seg).inst_id = inst.inst_id /\
  (LAST seg).inst_outputs = inst.inst_outputs /\
  EVERY (\a. a.inst_opcode = ASSIGN /\
    LENGTH a.inst_operands = 1 /\ LENGTH a.inst_outputs = 1) (FRONT seg)
Proof
  disch_then (strip_assume_tac o MATCH_MP sue_block_seg_prefix) >>
  simp[LAST_APPEND, FRONT_APPEND]
QED

Theorem sue_block_seg_nonphi:
  sue_block_seg_rel dfg s fn' inst seg /\ inst.inst_opcode <> PHI ==>
  EVERY (\j. j.inst_opcode <> PHI) seg
Proof
  strip_tac >> drule_then strip_assume_tac sue_block_seg_prefix >>
  gvs[EVERY_APPEND, EVERY_MEM] >> rpt strip_tac >>
  first_x_assum drule >> simp[]
QED

(* Only terminators can carry predecessor copies. *)
Theorem sue_block_seg_ordinary_exact:
  inst.inst_opcode <> PHI /\ ~is_terminator inst.inst_opcode ==>
  (sue_block_seg_rel dfg s fn' inst seg <=>
   ?si sj. sue_supply_extends s si /\
           sue_expand_inst_supply dfg si inst = (seg,sj))
Proof
  strip_tac >> simp[sue_block_seg_rel_def] >> iff_tac >> strip_tac
  >- (`out <> []` by
        (drule_then strip_assume_tac sue_expand_inst_supply_syntax >> simp[]) >>
      gvs[APPEND_FRONT_LAST] >> qexistsl [`si`, `sj`] >> simp[]) >>
  qexistsl [`si`, `sj`, `seg`] >> simp[] >>
  drule_then strip_assume_tac sue_expand_inst_supply_syntax >>
  simp[LAST_APPEND, FRONT_APPEND]
QED

Theorem sue_block_segs_shape:
  LIST_REL (sue_block_seg_rel dfg s fn') insts segs ==>
  LENGTH segs = LENGTH insts /\ EVERY (\seg. seg <> []) segs
Proof
  qid_spec_tac `segs` >> Induct_on `insts` >> Cases_on `segs` >>
  simp[] >> metis_tac[sue_block_seg_shape]
QED

(* The entry PHIs stay at their original indices, and ordinary execution
   starts at the same offset in both instruction lists. *)
Theorem sue_block_segs_phi_prefix:
  LIST_REL (sue_block_seg_rel dfg s fn') insts segs ==>
  phi_prefix_length (FLAT segs) = phi_prefix_length insts /\
  (!i. i <= phi_prefix_length insts ==> LENGTH (FLAT (TAKE i segs)) = i) /\
  (!i. i < phi_prefix_length insts ==>
    sue_block_seg_rel dfg s fn' (EL i insts) [EL i (FLAT segs)])
Proof
  qid_spec_tac `segs` >> Induct_on `insts`
  >- (Cases >> simp[phi_prefix_length_def]) >>
  gen_tac >> Cases_on `segs` >> simp[] >> strip_tac >>
  rename1 `sue_block_seg_rel dfg s fn' inst seg` >>
  Cases_on `inst.inst_opcode = PHI`
  >- (drule_all sue_block_seg_phi >> strip_tac >> gvs[phi_prefix_length_def] >>
      rpt conj_tac >> rpt gen_tac >> Cases_on `i` >>
      fs[TAKE_def]) >>
  `seg <> []` by metis_tac[sue_block_seg_shape] >>
  drule_all sue_block_seg_nonphi >>
  Cases_on `seg` >> gvs[phi_prefix_length_def, TAKE_def]
QED
