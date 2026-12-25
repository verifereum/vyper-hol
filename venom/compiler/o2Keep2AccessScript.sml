Theory o2Keep2Access
Ancestors
  o1ContractSue o2PtrRowBase ptrDiscipline memLocDefs contextCodegenRel codegenRel
  venomWf venomInst venomState venomExecSemantics list finite_map words dretShapeDefs

Theorem keep2_ranges_list_rel:
  inst_wf i /\ i.inst_opcode <> DRET /\ j.inst_opcode = i.inst_opcode /\
  LIST_REL (\op newop. eval_operand newop t = eval_operand op s /\
                      (!w. op = Lit w ==> newop = op))
    i.inst_operands j.inst_operands ==>
  source_memory_read_ranges j t = source_memory_read_ranges i s /\
  source_memory_write_ranges j t = source_memory_write_ranges i s
Proof
  strip_tac >>
  `LIST_REL (\op newop. eval_operand newop t = eval_operand op s)
      i.inst_operands j.inst_operands` by
    (fs[LIST_REL_EL_EQN] >> metis_tac[]) >>
  qabbrev_tac `k = i with inst_operands := j.inst_operands` >>
  `source_memory_read_ranges j t = source_memory_read_ranges k t /\
    source_memory_write_ranges j t = source_memory_write_ranges k t` by
    (simp[Abbr `k`, source_memory_read_ranges_def, source_memory_write_ranges_def,
          dret_memory_read_ranges_def, parse_dret_shape_def]) >>
  simp[] >> unabbrev_all_tac >> conj_tac
  >- (Cases_on `i.inst_opcode = LOG` >-
        (irule sue_rewritten_log_ranges >> simp[] >>
         fs[inst_wf_def, AllCaseEqs(), LIST_REL_CONS1] >> gvs[]) >>
      irule sue_rewritten_read_ranges_plain >> simp[]) >>
  irule sue_rewritten_write_ranges_plain >> simp[]
QED

Theorem keep2_ranges_map:
  inst_wf i /\ i.inst_opcode <> DRET /\ (!w. f (Lit w) = Lit w) /\
  (!op. MEM op i.inst_operands ==> eval_operand (f op) t = eval_operand op s) ==>
  source_memory_read_ranges (i with inst_operands := MAP f i.inst_operands) t =
    source_memory_read_ranges i s /\
  source_memory_write_ranges (i with inst_operands := MAP f i.inst_operands) t =
    source_memory_write_ranges i s
Proof
  strip_tac >> irule keep2_ranges_list_rel >> simp[LIST_REL_EL_EQN, EL_MAP, EL_MEM]

QED

Theorem mem_ofst_operand[local]:
  inst_wf i ==>
  (!ops. mem_read_ops i = SOME ops ==> MEM ops.iao_ofst i.inst_operands) /\
  (!ops. mem_write_ops i = SOME ops ==> MEM ops.iao_ofst i.inst_operands)
Proof
  Cases_on `i.inst_opcode` >> simp[mem_read_ops_def,mem_write_ops_def] >>
  rw[inst_wf_def,LENGTH_EQ_NUM_compute] >> gvs[AllCaseEqs(),REVERSE_APPEND] >>
  metis_tac[MEM,MEM_REVERSE]
QED

Theorem keep2_visit_memory_map:
  inst_wf i /\ i.inst_opcode <> DRET /\ j = i with inst_operands := MAP f i.inst_operands /\
  (!w. f (Lit w) = Lit w) /\
  (!op. MEM op i.inst_operands ==> eval_operand (f op) t = eval_operand op s) /\
  (!op. MEM op i.inst_operands /\ f op = Var u ==>
     ?v. op = Var v /\ (V u v \/ ?x. V u x /\ FLOOKUP E v = FLOOKUP E x)) /\
  a.iao_ofst = Var u /\
  ((mem_write_ops j = SOME a /\ MEM r (source_memory_write_ranges j t)) \/
   (mem_read_ops j = SOME a /\ MEM r (source_memory_read_ranges j t))) ==>
  ?b v. b.iao_ofst = Var v /\ f (Var v) = Var u /\
    (V u v \/ ?x. V u x /\ FLOOKUP E v = FLOOKUP E x) /\
    ((mem_write_ops i = SOME b /\ MEM r (source_memory_write_ranges i s)) \/
     (mem_read_ops i = SOME b /\ MEM r (source_memory_read_ranges i s)))
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >> drule_all keep2_ranges_map >> strip_tac >>
  `OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops j) =
      OPTION_MAP (\ops. f ops.iao_ofst) (mem_write_ops i) /\
    OPTION_MAP (\ops. ops.iao_ofst) (mem_read_ops j) =
      OPTION_MAP (\ops. f ops.iao_ofst) (mem_read_ops i)` by
    simp[mem_write_address_map,mem_read_address_map] >>
  `?b. f b.iao_ofst = Var u /\
    ((mem_write_ops i = SOME b /\ MEM r (source_memory_write_ranges i s)) \/
     (mem_read_ops i = SOME b /\ MEM r (source_memory_read_ranges i s)))` by
    (Cases_on `mem_write_ops i` >> Cases_on `mem_read_ops i` >> gvs[] >> metis_tac[]) >>
  `MEM b.iao_ofst i.inst_operands` by metis_tac[mem_ofst_operand] >>
  metis_tac[]
QED

Overload range_ok[local] = ``\lo G a rs.
  !off len. MEM (off,len) rs /\ len <> 0 /\
    (lo < off + len \/ ?ops. a = SOME ops /\ op_prov G ops.iao_ofst <> NONE) ==>
    ?ops v b sz. a = SOME ops /\ ops.iao_ofst = Var v /\
      FLOOKUP G v = SOME (b,sz) /\ b <= off /\ off + len <= b + sz``

Theorem range_access_map[local]:
  OPTION_MAP (\ops. ops.iao_ofst) a' = OPTION_MAP (\ops. f ops.iao_ofst) a /\
  (!ops. a = SOME ops ==> op_prov G' (f ops.iao_ofst) = op_prov G ops.iao_ofst) /\
  range_ok lo G a rs ==> range_ok lo G' a' rs
Proof
  Cases_on `a` >> Cases_on `a'` >> simp[] >> rpt strip_tac >>
  subgoal `?b sz. op_prov G' x'.iao_ofst = SOME (b,sz) /\ b <= off /\ off + len <= b + sz`
  >- (first_x_assum (qspecl_then [`off`,`len`] mp_tac) >>
      impl_tac >- metis_tac[] >> strip_tac >> qexistsl_tac [`b`,`sz`] >> gvs[op_prov_def]) >>
  Cases_on `x'.iao_ofst` >> fs[op_prov_def] >> metis_tac[]
QED

Theorem keep2_access_map:
  inst_wf i /\ j = i with inst_operands := MAP f i.inst_operands /\
  (!w. f (Lit w) = Lit w) /\ (!l. f (Label l) = Label l) /\
  (!op. MEM op i.inst_operands ==>
      eval_operand (f op) t = eval_operand op s /\ op_prov G' (f op) = op_prov G op) /\
  source_memory_read_ranges j t = source_memory_read_ranges i s /\
  source_memory_write_ranges j t = source_memory_write_ranges i s /\
  (in_revert_forward fn s ==> in_revert_forward fn' t) /\ access_ok lo G fn i s ==>
  access_ok lo G' fn' j t
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `OPTION_MAP (\ops. ops.iao_ofst) (mem_write_ops j) = OPTION_MAP (\ops. f ops.iao_ofst) (mem_write_ops i) /\
   OPTION_MAP (\ops. ops.iao_ofst) (mem_read_ops j) = OPTION_MAP (\ops. f ops.iao_ofst) (mem_read_ops i)` by
    simp[mem_write_address_map,mem_read_address_map] >>
  `(!ops. mem_write_ops i = SOME ops ==> op_prov G' (f ops.iao_ofst) = op_prov G ops.iao_ofst) /\
   (!ops. mem_read_ops i = SOME ops ==> op_prov G' (f ops.iao_ofst) = op_prov G ops.iao_ofst)` by
    metis_tac[mem_ofst_operand] >>
  PURE_REWRITE_TAC [access_ok_def] >>
  qpat_x_assum `access_ok _ _ _ _ _` (strip_assume_tac o REWRITE_RULE [access_ok_def]) >>
  conj_tac
  >- (strip_tac >> `~in_revert_forward fn s` by metis_tac[] >>
      `range_ok lo G (mem_write_ops i) (source_memory_write_ranges i s) /\
       range_ok lo G (mem_read_ops i) (source_memory_read_ranges i s)` by metis_tac[] >>
      conj_tac
      >- (mp_tac (Q.INST [`a` |-> `mem_write_ops i`,`a'` |-> `mem_write_ops j`,
           `rs` |-> `source_memory_write_ranges i s`] range_access_map) >> asm_rewrite_tac[]) >>
      mp_tac (Q.INST [`a` |-> `mem_read_ops i`,`a'` |-> `mem_read_ops j`,
           `rs` |-> `source_memory_read_ranges i s`] range_access_map) >> asm_rewrite_tac[]) >>
  rpt gen_tac >> disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  `?x y. i.inst_operands = [Var x; Var y] /\ f (Var x) = Var u /\ f (Var y) = Var w` by
    (qpat_x_assum `j.inst_operands = _` mp_tac >> simp[] >>
     Cases_on `i.inst_operands` >> simp[] >> Cases_on `t'` >> simp[] >>
     Cases_on `t''` >> simp[] >> Cases_on `h` >> Cases_on `h'` >> gvs[]) >>
  `j.inst_opcode = i.inst_opcode` by simp[] >>
  `i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ` by metis_tac[] >>
  `FLOOKUP G' u = FLOOKUP G x /\ FLOOKUP G' w = FLOOKUP G y /\
   eval_operand (Var u) t = eval_operand (Var x) s /\ eval_operand (Var w) t = eval_operand (Var y) s` by
    (qpat_x_assum `!op. MEM op i.inst_operands ==> _` (fn th => mp_tac (Q.SPEC `Var x` th) >> mp_tac (Q.SPEC `Var y` th)) >> simp[op_prov_def]) >>
  qpat_x_assum `!u w. _` (qspecl_then [`x`,`y`] mp_tac) >>
  fs[TO_FLOOKUP] >> metis_tac[]
QED

Theorem keep2_taint_map:
  j = i with inst_operands := MAP f i.inst_operands /\
  (!op. MEM op i.inst_operands ==>
    op_taint tn' (f op) = op_taint tn op /\ eval_operand (f op) t = eval_operand op s) /\
  tn'.t_mem = tn.t_mem /\
  source_memory_read_ranges j t = source_memory_read_ranges i s /\
  taint_ok (fn:ir_function) tn i s ==> taint_ok (fn':ir_function) tn' j t
Proof
  disch_then (map_every ASSUME_TAC o CONJUNCTS) >>
  PURE_REWRITE_TAC [taint_ok_def] >>
  qpat_x_assum `taint_ok _ _ _ _` (strip_assume_tac o REWRITE_RULE [taint_ok_def]) >>
  conj_tac
  >- (rpt strip_tac >>
      `?a. MEM a i.inst_operands /\ op = f a` by (qpat_x_assum `MEM op j.inst_operands` mp_tac >> simp[MEM_MAP] >> metis_tac[]) >>
      qpat_x_assum `!op. MEM op i.inst_operands /\ _ ==> _` (qspec_then `a` mp_tac) >>
      impl_tac >- metis_tac[] >>
      strip_tac >> gvs[] >> metis_tac[MEM]) >>
  map_every qx_gen_tac [`off`,`len`,`k`] >> strip_tac >> simp[] >>
  qpat_x_assum `!off len k. _` (qspecl_then [`off`,`len`,`k`] mp_tac) >> fs[] >> metis_tac[]
QED
