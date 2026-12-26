Theory o2M2vMssaSccpBodyScratch
Ancestors
  makeSsaCurrentCutInv makeSsaCurrentWfSsa makeSsaCurrentRuntime
  makeSsaCurrentCertificate makeSsaDefs o1FrameLockstep
  sccpDefs sccpProofsBase sccpSound o2M2vAoWalkEndpointsScratch
  venomInst venomWf venomExecProps venomFnInstsProofs livenessDefs
  finite_map list rich_list arithmetic

(* Only exact words and labels need to survive a rename. *)
Theorem m2v_mssa_sccp_operand:
  op_rename sg op op' /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a x <> CL_Top /\
         const_lookup a x <> CL_Bottom ==> const_lookup a x = const_lookup b n) /\
  const_eval_operand a op <> CL_Top /\ const_eval_operand a op <> CL_Bottom ==>
  const_eval_operand a op = const_eval_operand b op'
Proof
  Cases_on `op'` >> rw[op_rename_def, const_eval_operand_def] >>
  gvs[const_eval_operand_def] >> metis_tac[]
QED

Theorem m2v_mssa_sccp_eval_ops:
  !ops ops' ws. LIST_REL (op_rename sg) ops ops' /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a x <> CL_Top /\
         const_lookup a x <> CL_Bottom ==> const_lookup a x = const_lookup b n) /\
  const_eval_ops a ops = EvalConsts ws ==> const_eval_ops b ops' = EvalConsts ws
Proof
  Induct >- (Cases_on `ops'` >> simp[const_eval_ops_def]) >>
  qx_gen_tac `op` >> qx_gen_tac `ys` >> Cases_on `ys` >>
  simp[const_eval_ops_def] >> rpt strip_tac >>
  Cases_on `const_eval_operand a op` >> gvs[] >>
  Cases_on `const_eval_ops a ops` >> gvs[] >>
  rename1 `op_rename sg op op'` >>
  `const_eval_operand b op' = CL_Const c` by
    (`const_eval_operand a op = const_eval_operand b op'` suffices_by simp[] >>
     irule m2v_mssa_sccp_operand >> simp[] >> metis_tac[]) >>
  simp[]
QED

Theorem m2v_mssa_sccp_try_fold:
  LIST_REL (op_rename sg) ops ops' /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a x <> CL_Top /\
         const_lookup a x <> CL_Bottom ==> const_lookup a x = const_lookup b n) /\
  const_try_fold opc a ops <> CL_Top /\ const_try_fold opc a ops <> CL_Bottom ==>
  const_try_fold opc a ops = const_try_fold opc b ops'
Proof
  Cases_on `const_eval_ops a ops` >> simp[const_try_fold_def] >> strip_tac >>
  drule_all m2v_mssa_sccp_eval_ops >> simp[]
QED

(* For written variables, only a singleton assignment or arithmetic output
   can hold an exact constant. Other output lists write Bottom at every slot. *)
Theorem m2v_mssa_sccp_written_lookup:
  a.sl_executable /\ i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\
  MEM x i.inst_outputs ==>
  const_lookup (sccp_transfer_inst f i a).sl_vals x =
    if i.inst_outputs = [x] then
      if i.inst_opcode = ASSIGN then
        (case i.inst_operands of [op] => const_eval_operand a.sl_vals op
                              | _ => CL_Bottom)
      else if is_sccp_foldable i.inst_opcode then
        const_try_fold i.inst_opcode a.sl_vals i.inst_operands
      else CL_Bottom
    else CL_Bottom
Proof
  Cases_on `i.inst_outputs` >> simp[] >> Cases_on `t` >>
  simp[sccp_transfer_inst_def] >> strip_tac
  >- (Cases_on `i.inst_opcode = ASSIGN`
      >- (Cases_on `i.inst_operands` >> gvs[const_lookup_def, FLOOKUP_UPDATE] >>
          rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >>
          simp[FLOOKUP_UPDATE]) >>
      Cases_on `is_sccp_foldable i.inst_opcode` >>
      gvs[const_lookup_def, FLOOKUP_UPDATE]) >>
  `FLOOKUP (FOLDL (\m v. m |+ (v,CL_Bottom)) a.sl_vals i.inst_outputs) x =
   SOME CL_Bottom` by simp[foldl_fupdate_bottom] >>
  Cases_on `i.inst_opcode = ASSIGN` >> simp[] >>
  Cases_on `i.inst_operands` >> gvs[const_lookup_def, FLOOKUP_UPDATE] >>
  rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> simp[]
QED

Theorem m2v_mssa_sccp_written_pair:
  inst_pair sg i j /\ a.sl_executable /\ b.sl_executable /\
  i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\
  MEM x i.inst_outputs /\ MEM n j.inst_outputs /\
  (!v y. FLOOKUP sg v = SOME y /\ const_lookup a.sl_vals y <> CL_Top /\
     const_lookup a.sl_vals y <> CL_Bottom ==>
     const_lookup a.sl_vals y = const_lookup b.sl_vals v) /\
  const_lookup (sccp_transfer_inst f i a).sl_vals x <> CL_Top /\
  const_lookup (sccp_transfer_inst f i a).sl_vals x <> CL_Bottom ==>
  const_lookup (sccp_transfer_inst f i a).sl_vals x =
  const_lookup (sccp_transfer_inst g j b).sl_vals n
Proof
  simp[inst_pair_def] >> strip_tac >>
  simp[m2v_mssa_sccp_written_lookup] >>
  qpat_x_assum `const_lookup _ x <> CL_Top` mp_tac >>
  qpat_x_assum `const_lookup _ x <> CL_Bottom` mp_tac >>
  simp[m2v_mssa_sccp_written_lookup] >> strip_tac >> strip_tac >>
  `i.inst_outputs = [x]` by (CCONTR_TAC >> gvs[]) >>
  `j.inst_outputs = [n]` by
    (Cases_on `j.inst_outputs` >> gvs[LENGTH_EQ_NUM]) >>
  Cases_on `i.inst_opcode = ASSIGN`
  >- (Cases_on `i.inst_operands` >> gvs[] >>
      rename1 `i.inst_operands = op::ops` >> Cases_on `ops` >> gvs[] >>
      Cases_on `j.inst_operands` >> gvs[] >>
      drule_all m2v_mssa_sccp_operand >> simp[]) >>
  Cases_on `is_sccp_foldable i.inst_opcode` >> gvs[] >>
  drule_all m2v_mssa_sccp_try_fold >> simp[]
QED

Theorem m2v_mssa_sccp_ordinary_step:
  inst_pair sg i j /\
  current_last_output_slots sg i.inst_outputs j.inst_outputs sg' /\
  a.sl_executable /\ b.sl_executable /\
  i.inst_opcode <> PHI /\ ~is_terminator i.inst_opcode /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a.sl_vals x <> CL_Top /\
     const_lookup a.sl_vals x <> CL_Bottom ==>
     const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let a' = sccp_transfer_inst f i a in
  let b' = sccp_transfer_inst g j b in
  a'.sl_executable /\ b'.sl_executable /\
  !n x. FLOOKUP sg' n = SOME x /\ const_lookup a'.sl_vals x <> CL_Top /\
    const_lookup a'.sl_vals x <> CL_Bottom ==>
    const_lookup a'.sl_vals x = const_lookup b'.sl_vals n
Proof
  simp[sccp_transfer_executable, current_last_output_slots_def] >>
  rpt strip_tac >>
  qpat_x_assum `!n v. FLOOKUP sg' n = SOME v ==> _` drule >> strip_tac
  >- (`MEM x i.inst_outputs /\ MEM n j.inst_outputs` by metis_tac[EL_MEM] >>
      irule m2v_mssa_sccp_written_pair >> metis_tac[]) >>
  fs[const_lookup_def, sccp_transfer_non_output_flookup] >> metis_tac[]
QED

(* Work with a cut-indexed map, not a single global rename. *)
Theorem m2v_mssa_sccp_prefix_cut:
  LENGTH xs = LENGTH ys /\
  (!i. i < k ==> inst_pair (sg_at i) (EL i xs) (EL i ys) /\
    current_last_output_slots (sg_at i) (EL i xs).inst_outputs
      (EL i ys).inst_outputs (sg_at (SUC i)) /\
    (EL i xs).inst_opcode <> PHI /\ ~is_terminator (EL i xs).inst_opcode) /\
  k <= LENGTH xs /\ a.sl_executable /\ b.sl_executable /\
  (!n x. FLOOKUP (sg_at 0) n = SOME x /\ const_lookup a.sl_vals x <> CL_Top /\
    const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let p = FOLDL (\lat i. sccp_transfer_inst f i lat) a (TAKE k xs) in
  let q = FOLDL (\lat i. sccp_transfer_inst g i lat) b (TAKE k ys) in
  p.sl_executable /\ q.sl_executable /\
  !n x. FLOOKUP (sg_at k) n = SOME x /\ const_lookup p.sl_vals x <> CL_Top /\
    const_lookup p.sl_vals x <> CL_Bottom ==>
    const_lookup p.sl_vals x = const_lookup q.sl_vals n
Proof
  Induct_on `k` >- simp[] >>
  rpt strip_tac >>
  `k < LENGTH xs /\ k < LENGTH ys` by decide_tac >>
  `!i. i < k ==> inst_pair (sg_at i) (EL i xs) (EL i ys) /\
    current_last_output_slots (sg_at i) (EL i xs).inst_outputs
      (EL i ys).inst_outputs (sg_at (SUC i)) /\
    (EL i xs).inst_opcode <> PHI /\ ~is_terminator (EL i xs).inst_opcode` by
    (rpt strip_tac >> `i < SUC k` by decide_tac >> res_tac) >>
  `k <= LENGTH xs` by decide_tac >>
  first_x_assum (drule_all_then
    (strip_assume_tac o CONV_RULE (DEPTH_CONV BETA_CONV) o REWRITE_RULE[LET_THM])) >>
  `k < SUC k` by simp[] >>
  qpat_assum `!i. i < SUC k ==> _` (drule_then strip_assume_tac) >>
  simp[TAKE_SUC_BY_TAKE, FOLDL_SNOC] >>
  drule_all m2v_mssa_sccp_ordinary_step >> simp[]
QED

Theorem m2v_mssa_body_no_leading_phi:
  !bbs. EVERY (\i. i.inst_opcode <> PHI) (fn_insts_blocks bbs) ==>
    ~blocks_have_leading_phi bbs
Proof
  Induct >> simp[fn_insts_blocks_def, blocks_have_leading_phi_def] >>
  Cases_on `h.bb_instructions` >> gvs[]
QED

Theorem m2v_mssa_body_collect_phis_nil:
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block l fn.fn_blocks = SOME old ==> collect_phis old.bb_instructions = []
Proof
  strip_tac >>
  `EVERY (\i. i.inst_opcode <> PHI) old.bb_instructions` by
    (fs[EVERY_MEM] >> metis_tac[lookup_block_MEM, MEM_fn_insts]) >>
  Cases_on `old.bb_instructions` >> gvs[collect_phis_def]
QED

Theorem m2v_mssa_sccp_body_alignment:
  current_wf_phi_context s fn renamed s' A H events /\
  EVERY (\inst. inst.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block l fn.fn_blocks = SOME old /\ lookup_block l renamed = SOME new /\
  A l = current_block_annotations old pre /\ i < LENGTH old.bb_instructions ==>
  LENGTH new.bb_instructions = LENGTH pre + LENGTH old.bb_instructions /\
  (EL i old.bb_instructions).inst_opcode <> PHI /\
  inst_pair (current_cut_sg fn A renamed H events l i) (EL i old.bb_instructions)
    (EL (i + LENGTH pre) new.bb_instructions) /\
  current_last_output_slots (current_cut_sg fn A renamed H events l i)
    (EL i old.bb_instructions).inst_outputs
    (EL (i + LENGTH pre) new.bb_instructions).inst_outputs
    (current_cut_sg fn A renamed H events l (SUC i))
Proof
  strip_tac >>
  `~blocks_have_leading_phi fn.fn_blocks` by
    (irule m2v_mssa_body_no_leading_phi >> fs[fn_insts_def]) >>
  `collect_phis old.bb_instructions = []` by metis_tac[m2v_mssa_body_collect_phis_nil] >>
  mp_tac (Q.INST [`fn'` |-> `fn with fn_blocks := renamed`]
    current_cut_ordinary_alignment) >>
  simp[simplify_current_phis_if_def, ADD_COMM]
QED

Theorem m2v_mssa_sccp_phi_prefix:
  current_wf_phi_context s fn renamed s' A H events /\
  lookup_block l fn.fn_blocks = SOME old /\ lookup_block l renamed = SOME new /\
  A l = current_block_annotations old pre ==>
  EVERY (\i. i.inst_opcode = PHI) (TAKE (LENGTH pre) new.bb_instructions)
Proof
  strip_tac >>
  `?eb. entry_block fn = SOME eb` by
    (qpat_assum `lookup_block l fn.fn_blocks = _` (mp_tac o MATCH_MP lookup_block_MEM) >>
     Cases_on `fn.fn_blocks` >> simp[entry_block_def]) >>
  drule_all current_wf_phi_context_block_opcodes >> strip_tac >>
  `LENGTH pre' = LENGTH pre` by
    (`LENGTH (current_block_annotations old pre') =
      LENGTH (current_block_annotations old pre)` by metis_tac[] >>
     fs[current_block_annotations_def, current_inserted_annotations_def]) >>
  `MAP instruction_inst_opcode (TAKE (LENGTH pre) new.bb_instructions) =
   MAP instruction_inst_opcode pre'` by
    (once_rewrite_tac[MAP_TAKE] >>
     qpat_assum `MAP instruction_inst_opcode new.bb_instructions = _`
       (rewrite_tac o single) >>
     qpat_assum `LENGTH pre' = LENGTH pre` (once_rewrite_tac o single o SYM) >>
     simp[GSYM MAP_TAKE, TAKE_APPEND1, TAKE_LENGTH_ID_rwt]) >>
  `EVERY (\op. op = PHI) (MAP instruction_inst_opcode pre')` by simp[EVERY_MAP] >>
  `EVERY (\op. op = PHI) (MAP instruction_inst_opcode
     (TAKE (LENGTH pre) new.bb_instructions))` by simp[] >>
  fs[EVERY_MAP]
QED

Theorem m2v_mssa_sccp_skip_phis:
  !xs a. EVERY (\i. i.inst_opcode = PHI) xs ==>
    FOLDL (\lat i. sccp_transfer_inst f i lat) a xs = a
Proof
  Induct >> simp[sccp_transfer_phi_identity]
QED

Theorem m2v_mssa_sccp_front_skip:
  m < LENGTH xs /\ EVERY (\i. i.inst_opcode = PHI) (TAKE m xs) ==>
  FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT xs) =
  FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT (DROP m xs))
Proof
  strip_tac >>
  `DROP m xs <> []` by gvs[DROP_EQ_NIL] >>
  `FRONT xs = TAKE m xs ++ FRONT (DROP m xs)` by
    (qspec_then `m` (qspec_then `xs` mp_tac) TAKE_DROP >>
     metis_tac[FRONT_APPEND_NOT_NIL]) >>
  simp[FOLDL_APPEND, m2v_mssa_sccp_skip_phis]
QED

Theorem m2v_mssa_sccp_jmp_cut:
  i.inst_opcode = JMP /\ i.inst_outputs = [] /\ inst_pair sg i j /\
  current_last_output_slots sg i.inst_outputs j.inst_outputs sg' /\
  (!n x. FLOOKUP sg n = SOME x /\ const_lookup a.sl_vals x <> CL_Top /\
    const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let p = sccp_transfer_inst f i a in
  let q = sccp_transfer_inst g j b in
  !n x. FLOOKUP sg' n = SOME x /\ const_lookup p.sl_vals x <> CL_Top /\
    const_lookup p.sl_vals x <> CL_Bottom ==>
    const_lookup p.sl_vals x = const_lookup q.sl_vals n
Proof
  simp[inst_pair_def, current_last_output_slots_def] >>
  rw[sccp_transfer_terminator_vals, is_terminator_def] >>
  gvs[] >> metis_tac[]
QED

Theorem m2v_mssa_sccp_front_pair:
  xs <> [] /\ LENGTH xs = LENGTH ys /\
  (!i. i < LENGTH xs ==> inst_pair (sg_at i) (EL i xs) (EL i ys) /\
    current_last_output_slots (sg_at i) (EL i xs).inst_outputs
      (EL i ys).inst_outputs (sg_at (SUC i)) /\ (EL i xs).inst_opcode <> PHI) /\
  (!i. i < PRE (LENGTH xs) ==> ~is_terminator (EL i xs).inst_opcode) /\
  ((LAST xs).inst_opcode = JMP ==> (LAST xs).inst_outputs = []) /\
  a.sl_executable /\ b.sl_executable /\
  (!n x. FLOOKUP (sg_at 0) n = SOME x /\ const_lookup a.sl_vals x <> CL_Top /\
    const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let k = PRE (LENGTH xs) in
  let p = FOLDL (\lat i. sccp_transfer_inst f i lat) a (FRONT xs) in
  let q = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT ys) in
  inst_pair (sg_at k) (LAST xs) (LAST ys) /\
  p.sl_executable /\ q.sl_executable /\
  p.sl_targets = a.sl_targets /\ q.sl_targets = b.sl_targets /\
  (!n x. FLOOKUP (sg_at k) n = SOME x /\ const_lookup p.sl_vals x <> CL_Top /\
    const_lookup p.sl_vals x <> CL_Bottom ==>
    const_lookup p.sl_vals x = const_lookup q.sl_vals n) /\
  ((LAST xs).inst_opcode = JMP ==>
    let r = sccp_transfer_inst f (LAST xs) p in
    let t = sccp_transfer_inst g (LAST ys) q in
    !n x. FLOOKUP (sg_at (LENGTH xs)) n = SOME x /\ const_lookup r.sl_vals x <> CL_Top /\
      const_lookup r.sl_vals x <> CL_Bottom ==>
      const_lookup r.sl_vals x = const_lookup t.sl_vals n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ys <> [] /\ 0 < LENGTH xs` by (Cases_on `ys` >> Cases_on `xs` >> gvs[]) >>
  qabbrev_tac `k = PRE (LENGTH xs)` >>
  `k < LENGTH xs /\ k <= LENGTH xs /\ SUC k = LENGTH xs` by
    (fs[Abbr `k`] >> decide_tac) >>
  `!i. i < k ==> inst_pair (sg_at i) (EL i xs) (EL i ys) /\
    current_last_output_slots (sg_at i) (EL i xs).inst_outputs
      (EL i ys).inst_outputs (sg_at (SUC i)) /\
    (EL i xs).inst_opcode <> PHI /\ ~is_terminator (EL i xs).inst_opcode` by
    (rpt strip_tac >> `i < LENGTH xs` by decide_tac >> res_tac) >>
  `FRONT xs = TAKE k xs /\ FRONT ys = TAKE k ys` by
    simp[FRONT_BY_TAKE, Abbr `k`, PRE_SUB1, GSYM LENGTH_NIL] >>
  `LAST xs = EL k xs /\ LAST ys = EL k ys` by simp[LAST_EL, Abbr `k`] >>
  `EVERY (\i. ~is_terminator i.inst_opcode) (FRONT xs) /\
   EVERY (\i. ~is_terminator i.inst_opcode) (FRONT ys)` by
    (simp[EVERY_EL, LENGTH_TAKE_EQ, EL_TAKE] >> rpt strip_tac >>
     res_tac >> fs[inst_pair_def]) >>
  qpat_assum `!i. i < LENGTH xs ==> _` (drule_then strip_assume_tac) >>
  mp_tac (Q.INST [`k` |-> `k`] m2v_mssa_sccp_prefix_cut) >>
  simp[] >> strip_tac >>
  `current_last_output_slots (sg_at k) (LAST xs).inst_outputs
    (LAST ys).inst_outputs (sg_at (LENGTH xs))` by metis_tac[] >>
  `(FOLDL (\lat i. sccp_transfer_inst f i lat) a (TAKE k xs)).sl_targets = a.sl_targets /\
   (FOLDL (\lat i. sccp_transfer_inst g i lat) b (TAKE k ys)).sl_targets = b.sl_targets` by
    (qpat_assum `FRONT xs = _` (once_rewrite_tac o single o SYM) >>
     qpat_assum `FRONT ys = _` (once_rewrite_tac o single o SYM) >>
     simp[m2v_ao_walk_nonterm_fields]) >>
  simp[] >> disch_tac >>
  ` (EL k xs).inst_outputs = []` by fs[] >>
  drule_all m2v_mssa_sccp_jmp_cut >> simp[]
QED

Theorem m2v_mssa_sccp_body_cut:
  current_wf_phi_context s fn renamed s' A H events /\
  EVERY (\i. i.inst_opcode <> PHI) (fn_insts fn) /\
  lookup_block l fn.fn_blocks = SOME old /\ lookup_block l renamed = SOME new /\
  A l = current_block_annotations old pre /\ a.sl_executable /\ b.sl_executable /\
  (!n x. FLOOKUP (current_cut_sg fn A renamed H events l 0) n = SOME x /\
    const_lookup a.sl_vals x <> CL_Top /\ const_lookup a.sl_vals x <> CL_Bottom ==>
    const_lookup a.sl_vals x = const_lookup b.sl_vals n) ==>
  let xs = old.bb_instructions in
  let ys = new.bb_instructions in
  let g = fn with fn_blocks := renamed in
  let sg_at = current_cut_sg fn A renamed H events l in
  let k = PRE (LENGTH xs) in
  let p = FOLDL (\lat i. sccp_transfer_inst fn i lat) a (FRONT xs) in
  let q = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT ys) in
  xs <> [] /\ ys <> [] /\
  q = FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT (DROP (LENGTH pre) ys)) /\
  inst_pair (sg_at k) (LAST xs) (LAST ys) /\
  p.sl_executable /\ q.sl_executable /\
  p.sl_targets = a.sl_targets /\ q.sl_targets = b.sl_targets /\
  (!n x. FLOOKUP (sg_at k) n = SOME x /\ const_lookup p.sl_vals x <> CL_Top /\
    const_lookup p.sl_vals x <> CL_Bottom ==>
    const_lookup p.sl_vals x = const_lookup q.sl_vals n) /\
  ((LAST xs).inst_opcode = JMP ==>
    let r = sccp_transfer_inst fn (LAST xs) p in
    let t = sccp_transfer_inst g (LAST ys) q in
    !n x. FLOOKUP (sg_at (LENGTH xs)) n = SOME x /\ const_lookup r.sl_vals x <> CL_Top /\
      const_lookup r.sl_vals x <> CL_Bottom ==>
      const_lookup r.sl_vals x = const_lookup t.sl_vals n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `wf_function fn /\ fn_inst_wf fn` by fs[current_wf_phi_context_def] >>
  `MEM old fn.fn_blocks` by metis_tac[lookup_block_MEM] >>
  `bb_well_formed old` by metis_tac[wf_function_def] >>
  `old.bb_instructions <> []` by fs[bb_well_formed_def] >>
  `0 < LENGTH old.bb_instructions` by (Cases_on `old.bb_instructions` >> fs[]) >>
  `LENGTH new.bb_instructions = LENGTH pre + LENGTH old.bb_instructions` by
    (mp_tac (Q.INST [`i` |-> `0`] m2v_mssa_sccp_body_alignment) >> simp[]) >>
  `LENGTH pre < LENGTH new.bb_instructions` by decide_tac >>
  `new.bb_instructions <> []` by (Cases_on `new.bb_instructions` >> fs[]) >>
  drule_all m2v_mssa_sccp_phi_prefix >> strip_tac >>
  qabbrev_tac `xs = old.bb_instructions` >>
  qabbrev_tac `ys = new.bb_instructions` >>
  qabbrev_tac `zs = DROP (LENGTH pre) ys` >>
  qabbrev_tac `g = fn with fn_blocks := renamed` >>
  qabbrev_tac `sg_at = current_cut_sg fn A renamed H events l` >>
  `LAST zs = LAST ys /\ LENGTH xs = LENGTH zs` by
    simp[Abbr `zs`, last_drop, LENGTH_DROP] >>
  `!i. i < LENGTH xs ==> inst_pair (sg_at i) (EL i xs) (EL i zs) /\
    current_last_output_slots (sg_at i) (EL i xs).inst_outputs
      (EL i zs).inst_outputs (sg_at (SUC i)) /\ (EL i xs).inst_opcode <> PHI` by
    (gen_tac >> disch_tac >>
     `i + LENGTH pre < LENGTH ys` by decide_tac >>
     `EL i zs = EL (i + LENGTH pre) ys` by
       (simp[Abbr `zs`, EL_DROP]) >>
     unabbrev_all_tac >>
     drule_all m2v_mssa_sccp_body_alignment >> strip_tac >>
     asm_simp_tac bool_ss []) >>
  `!i. i < PRE (LENGTH xs) ==> ~is_terminator (EL i xs).inst_opcode` by
    (fs[bb_well_formed_def, Abbr `xs`] >> rpt strip_tac >>
     `i < LENGTH old.bb_instructions` by decide_tac >> res_tac >> fs[]) >>
  `(LAST xs).inst_opcode = JMP ==> (LAST xs).inst_outputs = []` by
    (`inst_wf (LAST xs)` by
       (simp[Abbr `xs`] >> fs[fn_inst_wf_def] >> metis_tac[LAST_MEM]) >>
     strip_tac >> fs[inst_wf_def]) >>
  `FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT ys) =
   FOLDL (\lat i. sccp_transfer_inst g i lat) b (FRONT zs)` by
    (simp[Abbr `zs`] >> irule m2v_mssa_sccp_front_skip >> simp[]) >>
  mp_tac (Q.INST [`ys` |-> `zs`, `f` |-> `fn`] m2v_mssa_sccp_front_pair) >>
  simp[]
QED
