Theory lowerDloadPtrCopiedSafety
Ancestors lowerDloadPtrRegion lowerDloadPtrRel lowerDloadPtrCompare lowerDloadPtrDynamicSupport
  lowerDloadPtrMCopy lowerDloadPtrLog lowerDloadPtrDelegateInterfaces
  lowerDloadPtrCallBuffers lowerDloadPtrCreate lowerDloadPtrCopy lowerDloadPtrBytesTransport
  lowerDloadPtrRetpcClean lowerDloadPtrJointScalar lowerDloadPtrTerminal lowerDloadPtrForward lowerDloadPtrJointNext lowerDloadDefs ptrDiscipline
  venomExecSemantics venomState venomInst lowerDloadSupplyProofs rich_list finite_map words list pred_set
  contextCodegenRel codegenRel memLocDefs pointerConfinedDefs arithmetic
  lowerDloadPtrAggregate lowerDloadPtrSupport lowerDloadPtrCall o1PassContract
  unitShapeDefs venomWf

Theorem dload_matched_defined_provenance:
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  (!v. op = Var v ==> v IN V) /\ eval_operand op t <> NONE ==>
  (op_prov G op = NONE <=> op_prov H op = NONE)
Proof
  strip_tac >>
  `eval_operand op s <> NONE` by metis_tac[dload_matched_operand_defined] >>
  Cases_on `eval_operand op s` >> Cases_on `eval_operand op t` >> gvs[] >>
  drule_all dload_matched_operand >>
  Cases_on `op_prov G op` >> Cases_on `op_prov H op` >>
  simp[dload_value_word_def]
QED

Theorem dload_copied_compare_access:
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\ tf <= fl /\ access_ok lo G f i s /\
  taint_ok f tn i s /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  (!v. v IN FDOM H ==> lookup_var v t <> NONE) /\
  (i.inst_opcode = LT \/ i.inst_opcode = GT \/ i.inst_opcode = EQ) /\
  i.inst_operands = [Var u; Var w] /\ (u IN FDOM H \/ w IN FDOM H) ==>
  ?b sz x y. FLOOKUP H u = SOME (b,sz) /\ FLOOKUP H w = SOME (b,sz) /\
    0 < sz /\ eval_operand (Var u) t = SOME x /\
    eval_operand (Var w) t = SOME y /\
    b <= w2n x /\ w2n x <= b+sz /\ b <= w2n y /\ w2n y <= b+sz
Proof
  strip_tac >>
  `u IN V /\ w IN V` by metis_tac[MEM] >>
  `!v. v IN V /\ v IN FDOM H ==> v IN FDOM G` by
    (rpt strip_tac >>
     `eval_operand (Var v) t <> NONE` by
       metis_tac[eval_operand_def] >>
     `op_prov G (Var v) = NONE <=> op_prov H (Var v) = NONE` by
       (drule dload_matched_defined_provenance >>
        disch_then (qspec_then `Var v` mp_tac) >> simp[]) >>
     gvs[op_prov_def, FLOOKUP_DEF]) >>
  `u IN FDOM G \/ w IN FDOM G` by metis_tac[] >>
  qpat_x_assum `access_ok lo G f i s` mp_tac >>
  simp[access_ok_def] >> strip_tac >>
  `eval_operand (Var u) t <> NONE /\ eval_operand (Var w) t <> NONE` by
    (gvs[dload_vars_match_def, eval_operand_def] >>
     metis_tac[optionTheory.NOT_SOME_NONE]) >>
  Cases_on `eval_operand (Var u) t` >>
  Cases_on `eval_operand (Var w) t` >> gvs[] >>
  rename1 `eval_operand (Var u) t = SOME xu` >>
  rename1 `eval_operand (Var w) t = SOME yw` >>
  `dload_value_word fl fs (op_taint tn (Var u))
    (FLOOKUP G u) (FLOOKUP H u) x xu /\
   dload_value_word fl fs (op_taint tn (Var w))
    (FLOOKUP G w) (FLOOKUP H w) y yw` by
    (gvs[dload_vars_match_def, eval_operand_def] >> metis_tac[]) >>
  `op_taint tn (Var u) = {} /\ op_taint tn (Var w) = {}` by
    (gvs[taint_ok_def] >> metis_tac[MEM]) >>
  `?qx qy. FLOOKUP H u = SOME qx /\ FLOOKUP H w = SOME qy` by
    (Cases_on `FLOOKUP H u` >> Cases_on `FLOOKUP H w` >>
     gvs[dload_value_word_def]) >>
  gvs[] >> PairCases_on `qx` >> PairCases_on `qy` >>
  mp_tac (Q.INST [`c` |-> `qx0`, `m` |-> `qx1`, `d` |-> `qy0`,
                  `k` |-> `qy1`, `n` |-> `sz`, `x'` |-> `xu`, `y'` |-> `yw`]
            dload_value_word_pointer_comparisons) >>
  impl_tac >- gvs[] >> strip_tac >> gvs[]
QED

Theorem dload_copied_fixed_read_range[local]:
  (i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD) /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b sz. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,sz) /\ b<=z /\ z+len<=b+sz)
Proof
  strip_tac >>
  (Cases_on `i.inst_operands` >> gvs[source_memory_read_ranges_def] >>
  rename1 `i.inst_operands = off::rest` >>
  Cases_on `rest` >> gvs[] >>
  Cases_on `eval_operand off t` >> gvs[] >>
  rename1 `eval_operand off t = SOME yt` >>
  `eval_operand off s <> NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `off` mp_tac) >> simp[] >> metis_tac[]) >>
  Cases_on `eval_operand off s` >> gvs[] >>
  rename1 `eval_operand off s = SOME xs` >>
  `op_taint tn off = {}` by
    (gvs[taint_ok_def] >> metis_tac[]) >>
  `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`off`] mp_tac) >> simp[] >> metis_tac[]) >>
  `((lo < w2n xs + 32 \/ op_prov G off <> NONE) ==>
    ?b n. op_prov G off = SOME (b,n) /\
      b <= w2n xs /\ w2n xs + 32 <= b+n)` by
    (gvs[access_ok_def, source_memory_read_ranges_def, mem_read_ops_def] >>
     strip_tac >> first_x_assum drule_all >> strip_tac >>
     gvs[op_prov_def] >> metis_tac[]) >>
  conj_tac
  >- (drule_all dload_value_contained_region >> metis_tac[w2n_11]) >>
  `((lo < w2n yt + 32 \/ op_prov H off <> NONE) ==>
    ?b n. op_prov H off = SOME (b,n) /\
      b <= w2n yt /\ w2n yt + 32 <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[]) >>
  simp[mem_read_ops_def] >> rpt strip_tac >>
  `?b n. op_prov H off = SOME (b,n) /\
    b <= w2n yt /\ w2n yt + 32 <= b+n` by metis_tac[] >>
  Cases_on `off` >> gvs[op_prov_def] >> metis_tac[])
QED

Theorem dload_copied_pair_read_size[local]:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT \/ i.inst_opcode = SHA3) /\
  i.inst_operands = [off;sz] /\ MEM i (fn_insts f) /\
  fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f ==>
  op_prov G sz = NONE
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_use_ok P (fn_pv P f) i` by metis_tac[fn_ptr_ok_def] >>
  `!u. sz = Var u ==> u NOTIN fn_pv P f` by
    (qpat_x_assum `_ \/ _` strip_assume_tac >>
     gvs[ptr_use_ok_def, is_pointer_preserving_op_def,
         mem_write_ops_def, mem_read_ops_def] >> rpt strip_tac >>
     qpat_x_assum `!v. _` (qspec_then `u` mp_tac) >>
     gvs[] >> Cases_on `off = Var u` >> gvs[]) >>
  Cases_on `sz` >> gvs[op_prov_def, FLOOKUP_DEF, SUBSET_DEF] >> metis_tac[]
QED

Theorem dload_copied_pair_read_range[local]:
  (i.inst_opcode = RETURN \/ i.inst_opcode = REVERT \/ i.inst_opcode = SHA3) /\
  i.inst_operands = [off;sz] /\ MEM i (fn_insts f) /\
  fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_prov G sz = NONE` by metis_tac[dload_copied_pair_read_size] >>
  `op_taint tn sz = {} /\ op_taint tn off = {}` by
    (gvs[taint_ok_def] >> metis_tac[]) >>
  `!v. sz = Var v ==> v IN V` by metis_tac[MEM] >>
  `eval_operand sz s = NONE <=> eval_operand sz t = NONE` by
    metis_tac[dload_matched_operand_defined] >>
  `eval_operand sz s = eval_operand sz t` by
    metis_tac[scalar_operand_equal] >>
  qpat_x_assum `_ \/ _` strip_assume_tac >>
  (gvs[source_memory_read_ranges_def, memory_range_of_operands_def] >>
   Cases_on `eval_operand off t` >> gvs[] >>
   Cases_on `eval_operand sz t` >> gvs[] >>
   rename1 `eval_operand off t = SOME yt` >>
   `eval_operand off s <> NONE` by
     (drule dload_matched_operand_defined >>
      disch_then (qspec_then `off` mp_tac) >> simp[] >> metis_tac[]) >>
   Cases_on `eval_operand off s` >> gvs[] >>
   rename1 `eval_operand off s = SOME xs` >>
   `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
     (drule dload_matched_operand >>
      disch_then (qspecl_then [`yt`,`xs`,`off`] mp_tac) >> simp[] >> metis_tac[]) >>
   rename1 `eval_operand sz t = SOME amount` >>
   `((lo < w2n xs + w2n amount \/ op_prov G off <> NONE) ==>
     ?b n. op_prov G off = SOME (b,n) /\
       b <= w2n xs /\ w2n xs + w2n amount <= b+n)` by
     (gvs[access_ok_def, source_memory_read_ranges_def,
          memory_range_of_operands_def, mem_read_ops_def] >>
      strip_tac >> first_x_assum drule_all >> strip_tac >>
      gvs[op_prov_def] >> metis_tac[]) >>
   conj_tac
   >- (drule_all dload_value_contained_region >> metis_tac[w2n_11]) >>
   `((lo < w2n yt + w2n amount \/ op_prov H off <> NONE) ==>
     ?b n. op_prov H off = SOME (b,n) /\
       b <= w2n yt /\ w2n yt + w2n amount <= b+n)` by
     (match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
        dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
   simp[mem_read_ops_def] >> rpt strip_tac >>
   `?b n. op_prov H off = SOME (b,n) /\
     b <= w2n yt /\ w2n yt + w2n amount <= b+n` by metis_tac[ADD_COMM] >>
   Cases_on `off` >> gvs[op_prov_def] >> metis_tac[ADD_COMM])
QED

Theorem dload_copied_mcopy_read_range[local]:
  i.inst_opcode = MCOPY /\ i.inst_operands = [dst;src;sz] /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_prov G sz = NONE /\ op_taint tn src = {} /\ op_taint tn sz = {}` by
    metis_tac[dload_mcopy_size_clean] >>
  `!v. sz = Var v ==> v IN V` by metis_tac[MEM] >>
  `eval_operand sz s = NONE <=> eval_operand sz t = NONE` by
    metis_tac[dload_matched_operand_defined] >>
  `eval_operand sz s = eval_operand sz t` by metis_tac[scalar_operand_equal] >>
  `eval_operand dst s = NONE <=> eval_operand dst t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `dst` mp_tac) >> simp[] >> metis_tac[MEM]) >>
  `eval_operand src s = NONE <=> eval_operand src t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `src` mp_tac) >> simp[] >> metis_tac[MEM]) >>
  gvs[source_memory_read_ranges_def] >>
  Cases_on `eval_operand dst t` >> gvs[] >>
  Cases_on `eval_operand src t` >> gvs[] >>
  Cases_on `eval_operand sz t` >> gvs[] >>
  Cases_on `eval_operand dst s` >> gvs[] >>
  Cases_on `eval_operand src s` >> gvs[] >>
  rename1 `eval_operand dst s = SOME xd` >>
  rename1 `eval_operand src t = SOME yt` >>
  rename1 `eval_operand src s = SOME xs` >>
  rename1 `eval_operand sz t = SOME amount` >>
  `dload_value_word fl fs {} (op_prov G src) (op_prov H src) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`src`] mp_tac) >> simp[] >> metis_tac[MEM]) >>
  `((lo < w2n xs + w2n amount \/ op_prov G src <> NONE) ==>
    ?b n. op_prov G src = SOME (b,n) /\
      b <= w2n xs /\ w2n xs + w2n amount <= b+n)` by
    (match_mp_tac (Q.INST [`dx` |-> `xd`, `sx` |-> `xs`]
       dload_mcopy_contained) >> simp[]) >>
  conj_tac
  >- (drule_all dload_value_contained_region >> metis_tac[w2n_11, ADD_COMM]) >>
  `((lo < w2n yt + w2n amount \/ op_prov H src <> NONE) ==>
    ?b n. op_prov H src = SOME (b,n) /\
      b <= w2n yt /\ w2n yt + w2n amount <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G src`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
  simp[mem_read_ops_def] >> rpt strip_tac >>
  `?b n. op_prov H src = SOME (b,n) /\
    b <= w2n yt /\ w2n yt + w2n amount <= b+n` by metis_tac[ADD_COMM] >>
  Cases_on `src` >> gvs[op_prov_def] >> metis_tac[ADD_COMM]
QED

Theorem dload_matched_operands_defined:
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  (!v. MEM (Var v) ops ==> v IN V) ==>
  (eval_operands ops s = NONE <=> eval_operands ops t = NONE)
Proof
  Induct_on `ops` >- simp[eval_operands_def] >>
  rpt strip_tac >>
  `eval_operand h s = NONE <=> eval_operand h t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `h` mp_tac) >> simp[] >> metis_tac[MEM]) >>
  `eval_operands ops s = NONE <=> eval_operands ops t = NONE` by metis_tac[MEM] >>
  Cases_on `eval_operand h s` >> Cases_on `eval_operand h t` >>
  Cases_on `eval_operands ops s` >> Cases_on `eval_operands ops t` >>
  gvs[eval_operands_def]
QED

Theorem dload_copied_log_read_range[local]:
  i.inst_opcode = LOG /\ i.inst_operands = Lit tc::REVERSE (off::sz::ops) /\
  LENGTH ops = w2n tc /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_prov G sz = NONE /\ op_taint tn sz = {} /\ op_taint tn off = {}` by
    (drule_all dload_log_scalar_clean >> simp[MEM_REVERSE] >> metis_tac[MEM]) >>
  `!v. sz = Var v ==> v IN V` by metis_tac[MEM, MEM_REVERSE] >>
  `eval_operand sz s = NONE <=> eval_operand sz t = NONE` by
    metis_tac[dload_matched_operand_defined] >>
  `eval_operand sz s = eval_operand sz t` by metis_tac[scalar_operand_equal] >>
  `eval_operands ops s = NONE <=> eval_operands ops t = NONE` by
    (drule dload_matched_operands_defined >>
     disch_then (qspec_then `ops` mp_tac) >> simp[] >> metis_tac[MEM, MEM_REVERSE]) >>
  `eval_operand off s = NONE <=> eval_operand off t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `off` mp_tac) >> simp[] >> metis_tac[MEM, MEM_REVERSE]) >>
  drule_all log_read_ops >> strip_tac >>
  gvs[source_memory_read_ranges_def, memory_range_of_operands_def, REVERSE_APPEND] >>
  Cases_on `eval_operands ops t` >> gvs[] >>
  Cases_on `eval_operand off t` >> gvs[] >>
  Cases_on `eval_operand sz t` >> gvs[] >>
  Cases_on `eval_operands ops s` >> gvs[] >>
  Cases_on `eval_operand off s` >> gvs[] >>
  rename1 `eval_operand off t = SOME yt` >>
  rename1 `eval_operand off s = SOME xs` >>
  rename1 `eval_operand sz t = SOME amount` >>
  `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`off`] mp_tac) >> simp[] >> metis_tac[MEM, MEM_REVERSE]) >>
  `((lo < w2n xs + w2n amount \/ op_prov G off <> NONE) ==>
    ?b n. op_prov G off = SOME (b,n) /\
      b <= w2n xs /\ w2n xs + w2n amount <= b+n)` by
    (gvs[access_ok_def, source_memory_read_ranges_def,
         memory_range_of_operands_def, REVERSE_APPEND] >>
     strip_tac >> first_x_assum drule_all >> strip_tac >>
     gvs[op_prov_def] >> metis_tac[]) >>
  conj_tac
  >- (drule_all dload_value_contained_region >> metis_tac[w2n_11, ADD_COMM]) >>
  `((lo < w2n yt + w2n amount \/ op_prov H off <> NONE) ==>
    ?b n. op_prov H off = SOME (b,n) /\
      b <= w2n yt /\ w2n yt + w2n amount <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
  rpt strip_tac >>
  `?b n. op_prov H off = SOME (b,n) /\
    b <= w2n yt /\ w2n yt + w2n amount <= b+n` by metis_tac[ADD_COMM] >>
  Cases_on `off` >> gvs[op_prov_def] >> metis_tac[ADD_COMM]
QED

Theorem dload_copied_call_read_range[local]:
  ((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs]) \/
   (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
   (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs])) /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_use_ok P (fn_pv P f) i` by metis_tac[fn_ptr_ok_def] >>
  `MEM off i.inst_operands /\ MEM sz i.inst_operands` by
    (qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` mp_tac >>
     strip_tac >> simp[]) >>
  `op_prov G sz = NONE /\ op_taint tn sz = {}` by
    (Cases_on `i.inst_opcode = DELEGATECALL`
     >- (`i.inst_operands = [gas;addr;off;sz;r;rs]` by fs[] >>
         `MEM sz [gas;addr;sz;rs]` by simp[] >>
         drule_all dload_delegate_scalar_safety >> simp[]) >>
     Q.SUBGOAL_THEN
       `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs] /\
          MEM sz [addr;value;sz;rs]) \/
         (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs] /\
          MEM sz [addr;sz;rs]))` assume_tac
     >- fs[] >>
     drule_all dload_call_operand_safety >> simp[]) >>
  `op_taint tn off = {}` by
    (qpat_x_assum `taint_ok f tn i s` mp_tac >>
     pure_rewrite_tac[taint_ok_def] >>
     disch_then (mp_tac o Q.SPEC `off` o CONJUNCT1) >> simp[] >>
     qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >> simp[]) >>
  `!op. MEM op i.inst_operands ==>
    (eval_operand op s = NONE <=> eval_operand op t = NONE)` by
    (rpt strip_tac >> drule dload_matched_operand_defined >>
     disch_then (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]) >>
  `eval_operand sz s = eval_operand sz t` by
    (irule scalar_operand_equal >> simp[] >> metis_tac[MEM]) >>
  `!u a n. MEM (a,n) (source_memory_read_ranges i u) <=>
     EVERY (\op. eval_operand op u <> NONE) i.inst_operands /\
     (?x w. eval_operand off u = SOME x /\ eval_operand sz u = SOME w /\
            a = w2n x /\ n = w2n w)` by
    (rpt gen_tac >>
     qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >>
     simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
     Cases_on `eval_operand gas u` >> simp[] >>
     Cases_on `eval_operand addr u` >> simp[] >>
     Cases_on `eval_operand value u` >> simp[] >>
     Cases_on `eval_operand r u` >> simp[] >>
     Cases_on `eval_operand rs u` >> simp[] >>
     Cases_on `eval_operand off u` >> simp[] >>
     Cases_on `eval_operand sz u` >> simp[]) >>
  qpat_assum `!u a n. MEM (a,n) _ <=> _`
    (qspecl_then [`t`,`z`,`len`] (mp_tac o iffLR)) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `yt` (qx_choose_then `amount` strip_assume_tac))) >>
  `EVERY (\op. eval_operand op s <> NONE) i.inst_operands` by
    (simp[EVERY_MEM] >> qx_gen_tac `arg` >> disch_tac >>
     qpat_assum `EVERY (\op. eval_operand op t <> NONE) _`
       (mp_tac o Q.SPEC `arg` o REWRITE_RULE[EVERY_MEM]) >> simp[]) >>
  `eval_operand off s <> NONE` by
    (qpat_assum `EVERY (\op. eval_operand op s <> NONE) _`
       (mp_tac o Q.SPEC `off` o REWRITE_RULE[EVERY_MEM]) >> simp[]) >>
  Cases_on `eval_operand off s` >- gvs[] >>
  rename1 `eval_operand off s = SOME xs` >>
  `MEM (w2n xs,len) (source_memory_read_ranges i s)` by
    (qpat_x_assum `!u a n. MEM (a,n) _ <=> _`
       (qspecl_then [`s`,`w2n xs`,`len`] (irule o iffRL)) >>
     simp[]) >>
  qpat_x_assum `!u a n. MEM (a,n) _ <=> _` kall_tac >>
  `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`off`] mp_tac) >> simp[] >> metis_tac[]) >>
  `?ops. mem_read_ops i = SOME ops /\ ops.iao_ofst = off` by
    (qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >>
     simp[mem_read_ops_def]) >>
  `((lo < w2n xs + len \/ op_prov G off <> NONE) ==>
    ?b n. op_prov G off = SOME (b,n) /\ b <= w2n xs /\ w2n xs + len <= b+n)` by
    (strip_tac >> qpat_x_assum `access_ok lo G f i s` mp_tac >>
     simp[access_ok_def] >> strip_tac >>
     qpat_x_assum `!off len. MEM (off,len) (source_memory_read_ranges i s) /\ _ ==> _`
       (qspecl_then [`w2n xs`,`len`] mp_tac) >> simp[] >>
     strip_tac >> gvs[op_prov_def]) >>
  qexists `w2n xs` >> simp[] >> conj_tac
  >- (drule_all dload_value_contained_region >> simp[]) >>
  `((lo < w2n yt + len \/ op_prov H off <> NONE) ==>
    ?b n. op_prov H off = SOME (b,n) /\ b <= w2n yt /\ w2n yt + len <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
  simp[] >> strip_tac >>
  `?b n. op_prov H off = SOME (b,n) /\ b <= w2n yt /\ w2n yt + len <= b+n` by
    metis_tac[ADD_COMM] >>
  Cases_on `off` >> gvs[op_prov_def] >> metis_tac[ADD_COMM]
QED

Theorem dload_copied_create_read_range[local]:
  ((i.inst_opcode = CREATE /\ i.inst_operands = [value;off;sz]) \/
   (i.inst_opcode = CREATE2 /\ i.inst_operands = [value;off;sz;salt])) /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_use_ok P (fn_pv P f) i` by metis_tac[fn_ptr_ok_def] >>
  Q.SUBGOAL_THEN
    `((i.inst_opcode = CREATE /\ i.inst_operands = [value;off;sz] /\
       MEM sz [value;sz]) \/
      (i.inst_opcode = CREATE2 /\ i.inst_operands = [value;off;sz;salt] /\
       MEM sz [value;sz;salt]))` assume_tac
  >- simp[] >>
  drule_all dload_create_operand_safety >> strip_tac >>
  `MEM sz i.inst_operands /\ MEM off i.inst_operands` by
    (qpat_assum `(i.inst_opcode = CREATE /\ _) \/ _` strip_assume_tac >> simp[]) >>
  `!op. MEM op i.inst_operands ==>
    (eval_operand op s = NONE <=> eval_operand op t = NONE)` by
    (rpt strip_tac >> drule dload_matched_operand_defined >>
     disch_then (qspec_then `op` mp_tac) >> metis_tac[]) >>
  `eval_operand sz s = eval_operand sz t` by
    (drule scalar_operand_equal >>
     disch_then irule >> metis_tac[]) >>
  `?yt amount. eval_operand off t = SOME yt /\
     eval_operand sz t = SOME amount /\ z = w2n yt /\ len = w2n amount /\
     (!op. MEM op i.inst_operands ==> eval_operand op t <> NONE)` by
    (qpat_x_assum `MEM (z,len) (source_memory_read_ranges i t)` mp_tac >>
     qpat_assum `(i.inst_opcode = CREATE /\ _) \/ _` strip_assume_tac >>
     simp[source_memory_read_ranges_def, memory_range_of_operands_def] >>
     Cases_on `eval_operand value t` >> simp[] >>
     Cases_on `eval_operand off t` >> simp[] >>
     Cases_on `eval_operand sz t` >> simp[]
     >- (rpt strip_tac >> gvs[]) >>
     Cases_on `eval_operand salt t` >> simp[] >>
     rpt strip_tac >> gvs[]) >>
  `!op. MEM op i.inst_operands ==> eval_operand op s <> NONE` by metis_tac[] >>
  `?xs. eval_operand off s = SOME xs` by
    (qpat_assum `!op. MEM op i.inst_operands ==> eval_operand op s <> NONE`
       (qspec_then `off` mp_tac) >>
     Cases_on `eval_operand off s` >> simp[]) >>
  `MEM (w2n xs,len) (source_memory_read_ranges i s)` by
    (qpat_assum `(i.inst_opcode = CREATE /\ _) \/ _` strip_assume_tac >>
     `eval_operand value s <> NONE` by
       (first_x_assum irule >> simp[]) >>
     Cases_on `eval_operand value s` >>
     gvs[source_memory_read_ranges_def, memory_range_of_operands_def] >>
     `eval_operand salt s <> NONE` by
       (first_x_assum irule >> simp[]) >>
     Cases_on `eval_operand salt s` >> gvs[]) >>
  `!v. off = Var v ==> v IN V` by metis_tac[] >>
  `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
    (drule_all dload_matched_operand >> simp[] >> metis_tac[]) >>
  `?ops. mem_read_ops i = SOME ops /\ ops.iao_ofst = off` by
    (qpat_assum `(i.inst_opcode = CREATE /\ _) \/ _` strip_assume_tac >>
     simp[mem_read_ops_def]) >>
  `((lo < w2n xs + len \/ op_prov G off <> NONE) ==>
    ?b n. op_prov G off = SOME (b,n) /\
      b <= w2n xs /\ w2n xs + len <= b+n)` by
    (strip_tac >> fs[access_ok_def] >>
     qpat_x_assum `!a n. MEM (a,n) (source_memory_read_ranges i s) /\ _ ==> _`
       (qspecl_then [`w2n xs`, `len`] mp_tac) >>
     simp[] >> strip_tac >> gvs[op_prov_def]) >>
  qexists `w2n xs` >> simp[] >> conj_tac
  >- (drule_all dload_value_contained_region >> simp[]) >>
  `((lo < z + len \/ op_prov H off <> NONE) ==>
    ?b n. op_prov H off = SOME (b,n) /\ b <= z /\ z + len <= b+n)` by
    (qpat_x_assum `z = w2n yt` SUBST_ALL_TAC >>
     match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
       dload_value_access_containment) >>
     asm_rewrite_tac[] >> metis_tac[]) >>
  simp[] >> strip_tac >>
  `?b n. op_prov H off = SOME (b,n) /\ b <= z /\ z + len <= b+n` by
    (fs[] >> metis_tac[]) >>
  Cases_on `off` >> gvs[op_prov_def]
QED


Theorem dload_copied_read_range:
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  i.inst_opcode <> DRET /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_read_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_read_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_read_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_read_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = MLOAD \/ i.inst_opcode = ILOAD`
  >- (irule dload_copied_fixed_read_range >> simp[] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = RETURN \/ i.inst_opcode = REVERT \/ i.inst_opcode = SHA3`
  >- (`?off sz. i.inst_operands = [off;sz]` by
        (namedCases_on `i.inst_operands` ["", "off rest"] >>
         gvs[source_memory_read_ranges_def] >>
         namedCases_on `rest` ["", "sz tail"] >> gvs[] >>
         Cases_on `tail` >> gvs[]) >>
      drule_all dload_copied_pair_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = MCOPY`
  >- (`?dst src sz. i.inst_operands = [dst;src;sz]` by
        (namedCases_on `i.inst_operands` ["", "dst rest"] >>
         gvs[source_memory_read_ranges_def] >>
         namedCases_on `rest` ["", "src tail"] >> gvs[] >>
         namedCases_on `tail` ["", "sz last"] >> gvs[] >>
         Cases_on `last` >> gvs[]) >>
      drule_all dload_copied_mcopy_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = LOG`
  >- (`?tc rest. i.inst_operands = Lit tc::rest /\ LENGTH rest = w2n tc+2` by
        (namedCases_on `i.inst_operands` ["", "tc rest"] >>
         gvs[source_memory_read_ranges_def] >> Cases_on `tc` >> gvs[] >>
         Cases_on `LENGTH rest = w2n c + 2` >> gvs[]) >>
      drule log_tail_layout >> strip_tac >>
      `i.inst_operands = Lit tc::REVERSE (a::sz::ops)` by metis_tac[] >>
      drule_all dload_copied_log_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = CALL`
  >- (`?gas addr value off sz r rs.
        i.inst_operands = [gas;addr;value;off;sz;r;rs]` by
        (namedCases_on `i.inst_operands` ["", "gas xs"] >> gvs[source_memory_read_ranges_def] >>
         namedCases_on `xs` ["", "addr ys"] >> gvs[] >>
         namedCases_on `ys` ["", "value zs"] >> gvs[] >>
         namedCases_on `zs` ["", "off ws"] >> gvs[] >>
         namedCases_on `ws` ["", "sz vs"] >> gvs[] >>
         namedCases_on `vs` ["", "r us"] >> gvs[] >>
         namedCases_on `us` ["", "rs tail"] >> gvs[] >>
         Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs]) \/
          (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
          (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_call_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = STATICCALL \/ i.inst_opcode = DELEGATECALL`
  >- (`?gas addr off sz r rs. i.inst_operands = [gas;addr;off;sz;r;rs]` by
        (namedCases_on `i.inst_operands` ["", "gas xs"] >> gvs[source_memory_read_ranges_def] >>
         namedCases_on `xs` ["", "addr ys"] >> gvs[] >>
         namedCases_on `ys` ["", "off zs"] >> gvs[] >>
         namedCases_on `zs` ["", "sz ws"] >> gvs[] >>
         namedCases_on `ws` ["", "r us"] >> gvs[] >>
         namedCases_on `us` ["", "rs tail"] >> gvs[] >> Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;Lit 0w;off;sz;r;rs]) \/
          (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
          (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_call_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = CREATE`
  >- (`?value off sz. i.inst_operands = [value;off;sz]` by
        (namedCases_on `i.inst_operands` ["", "value xs"] >> gvs[source_memory_read_ranges_def] >>
         namedCases_on `xs` ["", "off ys"] >> gvs[] >>
         namedCases_on `ys` ["", "sz tail"] >> gvs[] >> Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CREATE /\ i.inst_operands = [value;off;sz]) \/
          (i.inst_opcode = CREATE2 /\ i.inst_operands = [value;off;sz;Lit 0w]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_create_read_range >> simp[]) >>
  Cases_on `i.inst_opcode = CREATE2`
  >- (`?value off sz salt. i.inst_operands = [value;off;sz;salt]` by
        (namedCases_on `i.inst_operands` ["", "value xs"] >> gvs[source_memory_read_ranges_def] >>
         namedCases_on `xs` ["", "off ys"] >> gvs[] >>
         namedCases_on `ys` ["", "sz zs"] >> gvs[] >>
         namedCases_on `zs` ["", "salt tail"] >> gvs[] >> Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CREATE /\ i.inst_operands = [value;off;sz]) \/
          (i.inst_opcode = CREATE2 /\ i.inst_operands = [value;off;sz;salt]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_create_read_range >> simp[]) >>
  Cases_on `i.inst_opcode` >> gvs[source_memory_read_ranges_def]
QED

Theorem dload_copied_fixed_write_range[local]:
  (i.inst_opcode = MSTORE \/ i.inst_opcode = MSTORE8 \/ i.inst_opcode = ISTORE) /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_write_ranges i t) ==>
  ?a. MEM (a,len) (source_memory_write_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_write_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b sz. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,sz) /\ b<=z /\ z+len<=b+sz)
Proof
  strip_tac >>
  (namedCases_on `i.inst_operands` ["", "off rest"] >>
   gvs[source_memory_write_ranges_def] >>
   namedCases_on `rest` ["", "value tail"] >> gvs[] >>
   Cases_on `tail` >> gvs[] >>
   Cases_on `eval_operand off t` >>
   gvs[fixed_source_write_range_def] >>
   Cases_on `eval_operand value t` >> gvs[] >>
   rename1 `eval_operand off t = SOME yt` >>
   `eval_operand off s <> NONE /\ eval_operand value s <> NONE` by
     (conj_tac
      >- (drule dload_matched_operand_defined >>
          disch_then (qspec_then `off` mp_tac) >> simp[] >> metis_tac[]) >>
      drule dload_matched_operand_defined >>
      disch_then (qspec_then `value` mp_tac) >> simp[] >> metis_tac[]) >>
   Cases_on `eval_operand off s` >> Cases_on `eval_operand value s` >> gvs[] >>
   rename1 `eval_operand off s = SOME xs` >>
   `op_taint tn off = {}` by (gvs[taint_ok_def] >> metis_tac[]) >>
   `dload_value_word fl fs {} (op_prov G off) (op_prov H off) xs yt` by
     (drule dload_matched_operand >>
      disch_then (qspecl_then [`yt`,`xs`,`off`] mp_tac) >> simp[] >> metis_tac[]) >>
   `((lo < w2n xs + (if i.inst_opcode = MSTORE8 then 1 else 32) \/ op_prov G off <> NONE) ==>
      ?b n. op_prov G off = SOME (b,n) /\ b<=w2n xs /\ w2n xs+(if i.inst_opcode = MSTORE8 then 1 else 32)<=b+n)` by
     (gvs[access_ok_def, source_memory_write_ranges_def,
          fixed_source_write_range_def, mem_write_ops_def] >>
      strip_tac >> first_x_assum drule_all >> strip_tac >>
      gvs[op_prov_def] >> metis_tac[]) >>
   conj_tac
   >- (drule_all dload_value_contained_region >> simp[] >> metis_tac[w2n_11]) >>
   `((lo < w2n yt + (if i.inst_opcode = MSTORE8 then 1 else 32) \/ op_prov H off <> NONE) ==>
      ?b n. op_prov H off = SOME (b,n) /\ b<=w2n yt /\ w2n yt+(if i.inst_opcode = MSTORE8 then 1 else 32)<=b+n)` by
     (match_mp_tac (Q.INST [`p` |-> `op_prov G off`, `x` |-> `xs`]
        dload_value_access_containment) >> gvs[] >> metis_tac[]) >>
   simp[mem_write_ops_def] >> rpt strip_tac >>
   `?b n. op_prov H off = SOME (b,n) /\ b<=w2n yt /\ w2n yt+(if i.inst_opcode = MSTORE8 then 1 else 32)<=b+n` by (gvs[] >> metis_tac[]) >>
   Cases_on `off` >> gvs[op_prov_def] >> metis_tac[])
QED

Theorem dload_copied_mcopy_write_range[local]:
  i.inst_opcode = MCOPY /\ i.inst_operands = [dst;src;sz] /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_write_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_write_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_write_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_prov G sz = NONE /\ op_taint tn dst = {} /\ op_taint tn sz = {}` by
    metis_tac[dload_mcopy_size_clean] >>
  `!v. sz = Var v ==> v IN V` by metis_tac[MEM] >>
  `eval_operand sz s = NONE <=> eval_operand sz t = NONE` by
    metis_tac[dload_matched_operand_defined] >>
  `eval_operand sz s = eval_operand sz t` by metis_tac[scalar_operand_equal] >>
  `eval_operand dst s = NONE <=> eval_operand dst t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `dst` mp_tac) >> simp[] >> metis_tac[MEM]) >>
  `eval_operand src s = NONE <=> eval_operand src t = NONE` by
    (drule dload_matched_operand_defined >>
     disch_then (qspec_then `src` mp_tac) >> simp[] >> metis_tac[MEM]) >>
  gvs[source_memory_write_ranges_def, sized_source_write_range_def] >>
  Cases_on `eval_operand dst t` >> gvs[] >>
  Cases_on `eval_operand src t` >> gvs[] >>
  Cases_on `eval_operand sz t` >> gvs[] >>
  Cases_on `eval_operand dst s` >> gvs[] >>
  Cases_on `eval_operand src s` >> gvs[] >>
  rename1 `eval_operand src s = SOME sx` >>
  rename1 `eval_operand dst t = SOME yt` >>
  rename1 `eval_operand dst s = SOME xs` >>
  rename1 `eval_operand sz t = SOME amount` >>
  `dload_value_word fl fs {} (op_prov G dst) (op_prov H dst) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`dst`] mp_tac) >> simp[] >> metis_tac[MEM]) >>
  `((lo < w2n xs + w2n amount \/ op_prov G dst <> NONE) ==>
    ?b n. op_prov G dst = SOME (b,n) /\
      b <= w2n xs /\ w2n xs + w2n amount <= b+n)` by
    (match_mp_tac (Q.INST [`dx` |-> `xs`, `sx` |-> `sx`]
       dload_mcopy_contained) >> simp[]) >>
  conj_tac
  >- (drule_all dload_value_contained_region >> metis_tac[w2n_11, ADD_COMM]) >>
  `((lo < w2n yt + w2n amount \/ op_prov H dst <> NONE) ==>
    ?b n. op_prov H dst = SOME (b,n) /\
      b <= w2n yt /\ w2n yt + w2n amount <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G dst`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
  simp[mem_write_ops_def] >> rpt strip_tac >>
  `?b n. op_prov H dst = SOME (b,n) /\
    b <= w2n yt /\ w2n yt + w2n amount <= b+n` by metis_tac[ADD_COMM] >>
  Cases_on `dst` >> gvs[op_prov_def] >> metis_tac[ADD_COMM]
QED

Theorem dload_copied_external_write_range[local]:
  MEM i.inst_opcode [CODECOPY;CALLDATACOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES] /\
  i.inst_operands = (if i.inst_opcode = EXTCODECOPY then [addr;dst;off;sz] else [dst;off;sz]) /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_write_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_write_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_write_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `op_prov G sz = NONE /\ op_taint tn dst = {} /\ op_taint tn sz = {}` by
    (Cases_on `i.inst_opcode = DLOADBYTES`
     >- (`op_prov G sz = NONE /\ op_taint tn sz = {}` by
           (gvs[] >> drule_all dloadbytes_scalar_clean >> simp[] >> metis_tac[]) >>
         gvs[taint_ok_def] >> metis_tac[]) >>
     `MEM i.inst_opcode [CODECOPY;CALLDATACOPY;RETURNDATACOPY;EXTCODECOPY]` by gvs[] >>
     drule_all external_copy_scalar_clean >> simp[] >> metis_tac[]) >>
  `!v. sz = Var v ==> v IN V` by
    (Cases_on `i.inst_opcode = EXTCODECOPY` >> gvs[] >> metis_tac[MEM]) >>
  `eval_operand sz s = NONE <=> eval_operand sz t = NONE` by
    metis_tac[dload_matched_operand_defined] >>
  `eval_operand sz s = eval_operand sz t` by metis_tac[scalar_operand_equal] >>
  `!op. MEM op i.inst_operands ==> (eval_operand op s = NONE <=> eval_operand op t = NONE)` by
    (rpt strip_tac >> drule dload_matched_operand_defined >>
     disch_then (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]) >>
  qpat_x_assum `MEM i.inst_opcode _` strip_assume_tac >>
  (gvs[source_memory_write_ranges_def, sized_source_write_range_def] >>
   Cases_on `eval_operand addr t` >> gvs[] >>
   Cases_on `eval_operand dst t` >> gvs[] >>
   Cases_on `eval_operand off t` >> gvs[] >>
   Cases_on `eval_operand sz t` >> gvs[] >>
   `eval_operand dst s <> NONE /\ eval_operand off s <> NONE` by
     (conj_tac
      >- (qpat_x_assum `!op. _` (qspec_then `dst` mp_tac) >> simp[]) >>
      qpat_x_assum `!op. _` (qspec_then `off` mp_tac) >> simp[]) >>
   Cases_on `eval_operand dst s` >> Cases_on `eval_operand off s` >> gvs[] >>
   `i.inst_opcode = EXTCODECOPY ==> eval_operand addr s <> NONE` by
     (simp[] >> qpat_x_assum `!op. _` (qspec_then `addr` mp_tac) >> simp[]) >>
   Cases_on `eval_operand addr s` >> gvs[] >>
   (rename1 `eval_operand dst t = SOME yt` >>
   rename1 `eval_operand dst s = SOME xs` >>
   rename1 `eval_operand sz t = SOME amount` >>
   `dload_value_word fl fs {} (op_prov G dst) (op_prov H dst) xs yt` by
     (drule dload_matched_operand >>
      disch_then (qspecl_then [`yt`,`xs`,`dst`] mp_tac) >> simp[] >> metis_tac[MEM]) >>
   `((lo < w2n xs + w2n amount \/ op_prov G dst <> NONE) ==>
     ?b n. op_prov G dst = SOME (b,n) /\ b<=w2n xs /\ w2n xs+w2n amount<=b+n)` by
     (gvs[access_ok_def, source_memory_write_ranges_def,
          sized_source_write_range_def, mem_write_ops_def] >>
      Cases_on `eval_operand addr s` >> gvs[] >>
      strip_tac >> first_x_assum drule_all >> strip_tac >>
      gvs[op_prov_def] >> metis_tac[]) >>
   (conj_tac
   >- (drule_all dload_value_contained_region >> metis_tac[w2n_11, ADD_COMM]) >>
   `((lo < w2n yt + w2n amount \/ op_prov H dst <> NONE) ==>
     ?b n. op_prov H dst = SOME (b,n) /\ b<=w2n yt /\ w2n yt+w2n amount<=b+n)` by
     (match_mp_tac (Q.INST [`p` |-> `op_prov G dst`, `x` |-> `xs`]
        dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
   simp[mem_write_ops_def] >> rpt strip_tac >>
   `?b n. op_prov H dst = SOME (b,n) /\ b<=w2n yt /\ w2n yt+w2n amount<=b+n` by metis_tac[ADD_COMM] >>
   Cases_on `dst` >> gvs[op_prov_def] >> metis_tac[ADD_COMM])))
QED

Theorem dload_copied_call_write_range[local]:
  ((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs]) \/
   (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
   (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs])) /\
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_write_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_write_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_write_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `ptr_use_ok P (fn_pv P f) i` by metis_tac[fn_ptr_ok_def] >>
  `MEM r i.inst_operands /\ MEM rs i.inst_operands` by
    (qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >> simp[]) >>
  `op_prov G rs = NONE /\ op_taint tn rs = {}` by
    (Cases_on `i.inst_opcode = DELEGATECALL`
     >- (`i.inst_operands = [gas;addr;off;sz;r;rs]` by fs[] >>
         `MEM rs [gas;addr;sz;rs]` by simp[] >>
         drule_all dload_delegate_scalar_safety >> simp[]) >>
     Q.SUBGOAL_THEN
       `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs] /\
          MEM rs [addr;value;sz;rs]) \/
         (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs] /\
          MEM rs [addr;sz;rs]))` assume_tac
     >- fs[] >>
     drule_all dload_call_operand_safety >> simp[]) >>
  `op_taint tn r = {}` by
    (qpat_assum `taint_ok f tn i s` mp_tac >>
     pure_rewrite_tac[taint_ok_def] >>
     disch_then (mp_tac o Q.SPEC `r` o CONJUNCT1) >>
     qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >> simp[]) >>
  `!op. MEM op i.inst_operands ==>
    (eval_operand op s = NONE <=> eval_operand op t = NONE)` by
    (rpt strip_tac >> drule dload_matched_operand_defined >>
     disch_then (qspec_then `op` mp_tac) >> simp[] >> metis_tac[]) >>
  `eval_operand rs s = eval_operand rs t` by
    (irule scalar_operand_equal >> simp[] >> metis_tac[MEM]) >>
  `!u a n. MEM (a,n) (source_memory_write_ranges i u) <=>
     EVERY (\op. eval_operand op u <> NONE) i.inst_operands /\
     (?x w. eval_operand r u = SOME x /\ eval_operand rs u = SOME w /\
            a = w2n x /\ n = w2n w)` by
    (rpt gen_tac >>
     qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >>
     simp[source_memory_write_ranges_def] >>
     Cases_on `eval_operand gas u` >> simp[] >>
     Cases_on `eval_operand addr u` >> simp[] >>
     Cases_on `eval_operand value u` >> simp[] >>
     Cases_on `eval_operand off u` >> simp[] >>
     Cases_on `eval_operand sz u` >> simp[] >>
     Cases_on `eval_operand r u` >> simp[] >>
     Cases_on `eval_operand rs u` >> simp[]) >>
  qpat_assum `!u a n. MEM (a,n) _ <=> _`
    (qspecl_then [`t`,`z`,`len`] (mp_tac o iffLR)) >> simp[] >>
  disch_then (CONJUNCTS_THEN2 assume_tac
    (qx_choose_then `yt` (qx_choose_then `amount` strip_assume_tac))) >>
  `EVERY (\op. eval_operand op s <> NONE) i.inst_operands` by
    (simp[EVERY_MEM] >> qx_gen_tac `arg` >> disch_tac >>
     qpat_assum `EVERY (\op. eval_operand op t <> NONE) _`
       (mp_tac o Q.SPEC `arg` o REWRITE_RULE[EVERY_MEM]) >> simp[]) >>
  `eval_operand r s <> NONE` by
    (qpat_assum `EVERY (\op. eval_operand op s <> NONE) _`
       (mp_tac o Q.SPEC `r` o REWRITE_RULE[EVERY_MEM]) >> simp[]) >>
  Cases_on `eval_operand r s` >- gvs[] >>
  rename1 `eval_operand r s = SOME xs` >>
  `MEM (w2n xs,len) (source_memory_write_ranges i s)` by
    (qpat_x_assum `!u a n. MEM (a,n) _ <=> _`
       (qspecl_then [`s`,`w2n xs`,`len`] (irule o iffRL)) >> simp[]) >>
  qpat_x_assum `!u a n. MEM (a,n) _ <=> _` kall_tac >>
  `dload_value_word fl fs {} (op_prov G r) (op_prov H r) xs yt` by
    (drule dload_matched_operand >>
     disch_then (qspecl_then [`yt`,`xs`,`r`] mp_tac) >> simp[] >> metis_tac[]) >>
  `?ops. mem_write_ops i = SOME ops /\ ops.iao_ofst = r` by
    (qpat_assum `(i.inst_opcode = CALL /\ _) \/ _` strip_assume_tac >>
     simp[mem_write_ops_def]) >>
  `((lo < w2n xs + len \/ op_prov G r <> NONE) ==>
    ?b n. op_prov G r = SOME (b,n) /\ b <= w2n xs /\ w2n xs + len <= b+n)` by
    (strip_tac >> qpat_x_assum `access_ok lo G f i s` mp_tac >>
     simp[access_ok_def] >> strip_tac >>
     qpat_x_assum `!off len. MEM (off,len) (source_memory_write_ranges i s) /\ _ ==> _`
       (qspecl_then [`w2n xs`,`len`] mp_tac) >> simp[] >>
     strip_tac >> gvs[op_prov_def]) >>
  qexists `w2n xs` >> simp[] >> conj_tac
  >- (drule_all dload_value_contained_region >> simp[]) >>
  `((lo < w2n yt + len \/ op_prov H r <> NONE) ==>
    ?b n. op_prov H r = SOME (b,n) /\ b <= w2n yt /\ w2n yt + len <= b+n)` by
    (match_mp_tac (Q.INST [`p` |-> `op_prov G r`, `x` |-> `xs`]
       dload_value_access_containment) >> simp[] >> metis_tac[ADD_COMM]) >>
  simp[] >> strip_tac >>
  `?b n. op_prov H r = SOME (b,n) /\ b <= w2n yt /\ w2n yt + len <= b+n` by
    metis_tac[ADD_COMM] >>
  Cases_on `r` >> gvs[op_prov_def] >> metis_tac[ADD_COMM]
QED

Theorem dload_copied_write_range:
  MEM i (fn_insts f) /\ fn_ptr_ok P f /\ FDOM G SUBSET fn_pv P f /\
  i.inst_opcode <> DRET /\
  dload_vars_match fl fs V G H tn un s t /\ s.vs_labels = t.vs_labels /\
  dload_live_layout lo sf tf fs /\
  (!v. MEM (Var v) i.inst_operands ==> v IN V) /\
  access_ok lo G f i s /\ taint_ok f tn i s /\ ~in_revert_forward f s /\
  MEM (z,len) (source_memory_write_ranges i t) /\ len <> 0 ==>
  ?a. MEM (a,len) (source_memory_write_ranges i s) /\
    ((a = z /\ a+len <= lo) \/
     (?owner id b c n d. dload_live_site fs owner id b c n /\
       a=b+d /\ z=c+d /\ d+len<=n) \/
     (a = z /\ fl <= a /\ a + len < dimword (:256))) /\
    ((lo < z+len \/ ?ops. mem_write_ops i = SOME ops /\
       op_prov H ops.iao_ofst <> NONE) ==>
     ?ops v b n. mem_write_ops i = SOME ops /\ ops.iao_ofst = Var v /\
       FLOOKUP H v = SOME (b,n) /\ b<=z /\ z+len<=b+n)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  Cases_on `i.inst_opcode = MSTORE \/ i.inst_opcode = MSTORE8 \/ i.inst_opcode = ISTORE`
  >- (irule dload_copied_fixed_write_range >> simp[] >> metis_tac[]) >>
  Cases_on `i.inst_opcode = MCOPY`
  >- (`?dst src sz. i.inst_operands = [dst;src;sz]` by
        (namedCases_on `i.inst_operands` ["", "dst rest"] >>
         gvs[source_memory_write_ranges_def] >>
         namedCases_on `rest` ["", "src tail"] >> gvs[] >>
         namedCases_on `tail` ["", "sz last"] >> gvs[] >>
         Cases_on `last` >> gvs[]) >>
      drule_all dload_copied_mcopy_write_range >> simp[]) >>
  Cases_on `MEM i.inst_opcode [CODECOPY;CALLDATACOPY;RETURNDATACOPY;DLOADBYTES]`
  >- (`?dst off sz. i.inst_operands = [dst;off;sz]` by
        (qpat_x_assum `MEM i.inst_opcode _` strip_assume_tac >>
         namedCases_on `i.inst_operands` ["", "dst rest"] >>
         gvs[source_memory_write_ranges_def] >>
         namedCases_on `rest` ["", "off tail"] >> gvs[] >>
         namedCases_on `tail` ["", "sz last"] >> gvs[] >>
         Cases_on `last` >> gvs[]) >>
      `MEM i.inst_opcode [CODECOPY;CALLDATACOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES]` by gvs[] >>
      `i.inst_operands = (if i.inst_opcode = EXTCODECOPY then [Lit 0w;dst;off;sz] else [dst;off;sz])` by gvs[] >>
      drule_all dload_copied_external_write_range >> simp[]) >>
  Cases_on `i.inst_opcode = EXTCODECOPY`
  >- (`?addr dst off sz. i.inst_operands = [addr;dst;off;sz]` by
        (namedCases_on `i.inst_operands` ["", "addr rest"] >>
         gvs[source_memory_write_ranges_def] >>
         namedCases_on `rest` ["", "dst tail"] >> gvs[] >>
         namedCases_on `tail` ["", "off last"] >> gvs[] >>
         namedCases_on `last` ["", "sz fin"] >> gvs[] >>
         Cases_on `fin` >> gvs[]) >>
      `MEM i.inst_opcode [CODECOPY;CALLDATACOPY;RETURNDATACOPY;EXTCODECOPY;DLOADBYTES]` by simp[] >>
      `i.inst_operands = (if i.inst_opcode = EXTCODECOPY then [addr;dst;off;sz] else [dst;off;sz])` by simp[] >>
      drule_all dload_copied_external_write_range >> simp[]) >>
  Cases_on `i.inst_opcode = CALL`
  >- (`?gas addr value off sz r rs.
        i.inst_operands = [gas;addr;value;off;sz;r;rs]` by
        (namedCases_on `i.inst_operands` ["", "gas xs"] >> gvs[source_memory_write_ranges_def] >>
         namedCases_on `xs` ["", "addr ys"] >> gvs[] >>
         namedCases_on `ys` ["", "value zs"] >> gvs[] >>
         namedCases_on `zs` ["", "off ws"] >> gvs[] >>
         namedCases_on `ws` ["", "sz vs"] >> gvs[] >>
         namedCases_on `vs` ["", "r us"] >> gvs[] >>
         namedCases_on `us` ["", "rs tail"] >> gvs[] >>
         Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;value;off;sz;r;rs]) \/
          (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
          (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_call_write_range >> simp[]) >>
  Cases_on `i.inst_opcode = STATICCALL \/ i.inst_opcode = DELEGATECALL`
  >- (`?gas addr off sz r rs. i.inst_operands = [gas;addr;off;sz;r;rs]` by
        (namedCases_on `i.inst_operands` ["", "gas xs"] >> gvs[source_memory_write_ranges_def] >>
         namedCases_on `xs` ["", "addr ys"] >> gvs[] >>
         namedCases_on `ys` ["", "off zs"] >> gvs[] >>
         namedCases_on `zs` ["", "sz ws"] >> gvs[] >>
         namedCases_on `ws` ["", "r us"] >> gvs[] >>
         namedCases_on `us` ["", "rs tail"] >> gvs[] >> Cases_on `tail` >> gvs[]) >>
      Q.SUBGOAL_THEN
        `((i.inst_opcode = CALL /\ i.inst_operands = [gas;addr;Lit 0w;off;sz;r;rs]) \/
          (i.inst_opcode = STATICCALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]) \/
          (i.inst_opcode = DELEGATECALL /\ i.inst_operands = [gas;addr;off;sz;r;rs]))`
        assume_tac >- simp[] >>
      drule_all dload_copied_call_write_range >> simp[]) >>
  Cases_on `i.inst_opcode` >> gvs[source_memory_write_ranges_def]
QED

Theorem dload_copied_forward_guard:
  o1_ctx_shape C /\ MEM f C.ctx_functions /\
  dload_control_match q f g s t i [i] 0 /\ ir_supply_covers_fn q f /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks) /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks) /\
  in_revert_forward f s /\
  (source_memory_read_ranges i s <> [] \/ source_memory_write_ranges i s <> [] \/
   source_memory_read_ranges i t <> [] \/ source_memory_write_ranges i t <> []) ==>
  in_revert_forward g t
Proof
  strip_tac >>
  drule_all dload_control_cover_block >> strip_tac >>
  `?j. revert_forward_pair bb s.vs_inst_idx j \/
       revert_forward_pair bb j s.vs_inst_idx` by
    (gvs[in_revert_forward_def, revert_forward_at_def] >> metis_tac[]) >>
  (drule_all lower_dload_block_supply_forward_pair >> strip_tac >>
   gvs[] >> simp[in_revert_forward_def, revert_forward_at_def] >> metis_tac[])
QED

Theorem dload_fetch_after_entry[local]:
  enters_block fn s t /\ lookup_block t.vs_current_bb fn.fn_blocks = SOME bb ==>
  t.vs_inst_idx = phi_prefix_length bb.bb_instructions
Proof
  rw[enters_block_def] >>
  drule_then assume_tac venomExecProofsTheory.eval_phis_preserves_current_bb >> gvs[]
QED

Theorem dload_backward_operand_return[local]:
  bind_outputs i.inst_outputs ret.iret_values
    (adopt_return_fmp ret (merge_callee_state s se)) = SOME t ==>
  t.vs_current_bb = s.vs_current_bb /\
  (!op p. i.inst_opcode = INVOKE /\ step_back_assign i op = SOME p ==>
    eval_operand op t = eval_operand p s)
Proof
  strip_tac >> conj_tac
  >- (`t.vs_current_bb = (adopt_return_fmp ret (merge_callee_state s se)).vs_current_bb` by
        (irule venomInstProofs1Theory.bind_outputs_preserves >>
         simp[update_var_def] >> metis_tac[]) >>
      Cases_on `ret.iret_adopt_fmp` >> gvs[adopt_return_fmp_def, merge_callee_state_def]) >>
  rpt strip_tac >> Cases_on `op` >> gvs[step_back_assign_def, AllCaseEqs(), eval_operand_def]
  >- (drule_all dftGasInvCallPartnerTheory.inv_bind_outputs_lookup_outside >>
      Cases_on `ret.iret_adopt_fmp` >>
      simp[adopt_return_fmp_def, merge_callee_state_def, lookup_var_def]) >>
  `t.vs_labels = (adopt_return_fmp ret (merge_callee_state s se)).vs_labels` by
    (irule venomInstProofs1Theory.bind_outputs_preserves >>
     simp[update_var_def] >> metis_tac[]) >>
  Cases_on `ret.iret_adopt_fmp` >> gvs[adopt_return_fmp_def, merge_callee_state_def]
QED

Theorem dload_forward_prefix_advance[local]:
  get_instruction bb s.vs_inst_idx = SOME i /\
  (!p q. same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
          eval_operand p s = eval_operand q s) /\
  (!a b. step_back_assign i a = SOME b ==> eval_operand a t = eval_operand b s) /\
  same_after_assigns (REVERSE (TAKE (SUC s.vs_inst_idx) bb.bb_instructions)) p q ==>
  eval_operand p (t with vs_inst_idx := SUC s.vs_inst_idx) =
  eval_operand q (t with vs_inst_idx := SUC s.vs_inst_idx)
Proof
  simp[instIdxIndepTheory.eval_op_inst_idx] >>
  strip_tac >> Cases_on `p = q` >- simp[] >>
  gvs[get_instruction_def, AllCaseEqs(), TAKE_SUC_BY_TAKE, REVERSE_SNOC,
      same_after_assigns_def] >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) p` >> gvs[] >>
  Cases_on `step_back_assign (EL s.vs_inst_idx bb.bb_instructions) q` >> gvs[] >>
  metis_tac[]
QED

(* Forwarding compares each resolved operand with the copy operand at
   the opener. This prefix invariant validates those comparisons, including
   in callers suspended across INVOKE. *)
Theorem dload_reached_resolver_prefix[local]:
  !vs ctx stk PG G tn fn i s.
    frame_reachable vs ctx stk PG G tn fn i s ==>
    (!bb p q. ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
       lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
       same_after_assigns (REVERSE (TAKE s.vs_inst_idx bb.bb_instructions)) p q ==>
       eval_operand p s = eval_operand q s) /\
    EVERY (\cf. active_inst cf.cf_fn cf.cf_inst cf.cf_state /\
      cf.cf_inst.inst_opcode = INVOKE /\
      !bb p q. ALL_DISTINCT (MAP (\bb. bb.bb_label) cf.cf_fn.fn_blocks) /\
        lookup_block cf.cf_state.vs_current_bb cf.cf_fn.fn_blocks = SOME bb /\
        same_after_assigns (REVERSE (TAKE cf.cf_state.vs_inst_idx bb.bb_instructions)) p q ==>
        eval_operand p cf.cf_state = eval_operand q cf.cf_state) stk
Proof
  `!is p q. same_after_assigns (REVERSE (TAKE (phi_prefix_length is) is)) p q ==>
      p = q` by
    (rpt gen_tac >>
     `EVERY (\i. i.inst_opcode <> ASSIGN) (REVERSE (TAKE (phi_prefix_length is) is))` by
       (simp[EVERY_REVERSE] >>
        qspec_then `is` mp_tac analysisSimProofsBaseTheory.phi_prefix_all_phi >>
        simp[EVERY_MEM] >> rpt strip_tac >> first_x_assum drule >> simp[]) >>
     pop_assum (mp_tac o MATCH_MP same_after_nonassign_chunk) >>
     disch_then (qspecl_then [`[]`, `p`, `q`] mp_tac) >>
     simp[same_after_assigns_def] >> metis_tac[]) >>
  ho_match_mp_tac frame_reachable_ind >> rpt conj_tac
  >- (rpt strip_tac >> simp[] >> drule_all dload_fetch_after_entry >> metis_tac[])
  >- (rpt strip_tac >> simp[] >>
      rename1 `step_inst _ _ inst s = OK t` >>
      `t.vs_current_bb = s.vs_current_bb` by
        (drule_all venomInstProofsTheory.step_preserves_control_flow >> simp[]) >>
      `!op p. step_back_assign inst op = SOME p ==> eval_operand op t = eval_operand p s` by
        (Cases
         >- simp[step_back_assign_def, eval_operand_def]
         >- (rename1 `step_back_assign inst (Var v) = SOME _ ==> _` >>
             rpt strip_tac >> Cases_on `MEM v inst.inst_outputs`
             >- (`inst.inst_opcode = ASSIGN` by
                   (Cases_on `inst.inst_opcode = ASSIGN` >> gvs[step_back_assign_def]) >>
                 drule lowerDloadPtrOrdinaryTheory.assign_step_success >>
                 disch_then (fn th =>
                   qpat_x_assum `step_inst _ _ inst s = OK t`
                     (strip_assume_tac o REWRITE_RULE [th])) >>
                 gvs[] >> rename1 `eval_operand (Var out) _ = _` >>
                 drule_all contextCodegenRelPropsTheory.step_back_assign_copy >>
                 disch_then (qspec_then `Var out` assume_tac) >>
                 gvs[eval_operand_def, update_var_def, lookup_var_def, FLOOKUP_UPDATE]) >>
             `step_back_assign inst (Var v) = SOME (Var v)` by
               (irule contextCodegenRelPropsTheory.step_back_assign_no_write >> simp[]) >>
             `lookup_var v t = lookup_var v s` by
               (drule_all venomInstProofsTheory.step_preserves_non_output_vars >> simp[]) >>
             gvs[eval_operand_def]) >>
         drule_then assume_tac venomExecProofsTheory.step_inst_preserves_labels_always >>
         simp[step_back_assign_def, eval_operand_def]) >>
      gvs[] >>
      `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
      `ALL_DISTINCT (fn_labels fn)` by simp[fn_labels_def] >>
      `get_instruction bb s.vs_inst_idx = SOME inst` by
        (qpat_assum `active_inst fn inst s`
           (mp_then (Pos last) mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
         simp[]) >>
      irule dload_forward_prefix_advance >> goal_assum (drule_at Any) >>
      simp[])
  >- (rpt strip_tac >> simp[] >> drule_all dload_fetch_after_entry >> metis_tac[])
  >- (rpt strip_tac >> gvs[] >> drule_all dload_fetch_after_entry >> metis_tac[]) >>
  rpt strip_tac >> gvs[] >>
  drule dload_backward_operand_return >> strip_tac >> gvs[] >>
  `lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb` by metis_tac[] >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by simp[fn_labels_def] >>
  `get_instruction bb f.cf_state.vs_inst_idx = SOME f.cf_inst` by
    (qpat_assum `active_inst f.cf_fn f.cf_inst f.cf_state`
       (mp_then (Pos last) mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     simp[]) >>
  irule dload_forward_prefix_advance >> goal_assum (drule_at Any) >>
  simp[]
QED

Theorem dload_forward_resolve_snoc[local]:
  a < k /\ get_instruction bb k = SOME i ==>
  REVERSE (TAKE (k - a) (DROP (SUC a) bb.bb_instructions)) =
  i :: REVERSE (TAKE (k - SUC a) (DROP (SUC a) bb.bb_instructions))
Proof
  strip_tac >> gvs[get_instruction_def, AllCaseEqs()] >>
  `k - a = SUC (k - SUC a) /\ k - SUC a + SUC a = k` by decide_tac >>
  `k - SUC a < LENGTH (DROP (SUC a) bb.bb_instructions)` by
    (simp[LENGTH_DROP] >> decide_tac) >>
  asm_simp_tac bool_ss [TAKE_SUC_BY_TAKE, REVERSE_SNOC, EL_DROP]
QED

Theorem dload_forward_copy_clears[local]:
  i.inst_opcode = RETURNDATACOPY /\ i.inst_operands = [d;b;n] /\
  step_inst fuel C i s = OK t ==>
  (!p. eval_operand p (t with vs_inst_idx := k) = eval_operand p s) /\
  DISJOINT (range_bytes (memory_range_of_operands d n s))
    (step_taint i s t tn).t_mem
Proof
  strip_tac >> gvs[step_inst_non_invoke, step_inst_base_opcode_eqs, AllCaseEqs()] >>
  simp[instIdxIndepTheory.eval_op_inst_idx,
       venomMemPropsTheory.eval_operand_write_memory_with_expansion] >>
  simp[step_taint_def, mem_taint_def, written_taint_def, step_writes_def,
    source_memory_write_ranges_def, sized_source_write_range_def,
    memory_range_of_operands_def, DISJOINT_DEF, EXTENSION] >> metis_tac[]
QED

Theorem dload_forward_assign_range[local]:
  i.inst_opcode = ASSIGN /\ step_inst fuel C i s = OK t ==>
  memory_range_of_operands p sz (t with vs_inst_idx := k) =
    memory_range_of_operands
      (resolve_block_assigns [i] p) (resolve_block_assigns [i] sz) s /\
  (step_taint i s t tn).t_mem = tn.t_mem
Proof
  strip_tac >> qpat_x_assum `step_inst _ _ i s = OK t` mp_tac >>
  simp[lowerDloadPtrOrdinaryTheory.assign_step_success] >> strip_tac >> gvs[] >>
  reverse conj_tac
  >- (drule_all lowerDloadPtrOrdinaryTheory.assign_ghost_updates >> simp[]) >>
  rename1 `memory_range_of_operands p sz (update_var out v s with vs_inst_idx := k) = _` >>
  `!op. eval_operand op (update_var out v s) =
     eval_operand (resolve_block_assigns [i] op) s` by
    (Cases >> simp[eval_operand_def, resolve_block_assigns_def, update_var_def,
      lookup_var_def, FLOOKUP_UPDATE] >> rw[eval_operand_def, lookup_var_def]) >>
  simp[memory_range_of_operands_def, instIdxIndepTheory.eval_op_inst_idx]
QED

(* After the opener, every ASSIGN carries the clean range forward, with
   the operands interpreted through the window's backwards resolver. *)
Theorem dload_forward_window_clean[local]:
  !vs ctx stk PG G tn fn i s.
    frame_reachable vs ctx stk PG G tn fn i s ==>
    !bb a j copy d src n p sz.
      ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
      lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
      revert_forward_pair bb a j /\ a < s.vs_inst_idx /\ s.vs_inst_idx <= j /\
      get_instruction bb a = SOME copy /\ copy.inst_operands = [d;src;n] /\
      same_after_assigns (REVERSE (TAKE a bb.bb_instructions)) d
        (resolve_block_assigns
          (REVERSE (TAKE (s.vs_inst_idx - SUC a) (DROP (SUC a) bb.bb_instructions))) p) /\
      same_after_assigns (REVERSE (TAKE a bb.bb_instructions)) n
        (resolve_block_assigns
          (REVERSE (TAKE (s.vs_inst_idx - SUC a) (DROP (SUC a) bb.bb_instructions))) sz) ==>
      DISJOINT (range_bytes (memory_range_of_operands p sz s)) tn.t_mem
Proof
  `!bb a j. revert_forward_pair bb a j ==> phi_prefix_length bb.bb_instructions <= a` by
    (rpt strip_tac >>
     CCONTR_TAC >> `a < phi_prefix_length bb.bb_instructions` by decide_tac >>
     drule venomExecProofsTheory.phi_prefix_length_el_phi >> strip_tac >>
     gvs[revert_forward_pair_def, get_instruction_def, AllCaseEqs()]) >>
  ho_match_mp_tac frame_reachable_strongind >> rpt conj_tac
  >- (rpt strip_tac >> drule_all dload_fetch_after_entry >>
      qpat_assum `!bb a j. revert_forward_pair bb a j ==> _` drule >> decide_tac)
  >- suspend "next"
  >- (rpt strip_tac >> drule_all dload_fetch_after_entry >>
      qpat_assum `!bb a j. revert_forward_pair bb a j ==> _` drule >> decide_tac)
  >- (rpt strip_tac >> drule_all dload_fetch_after_entry >>
      qpat_assum `!bb a j. revert_forward_pair bb a j ==> _` drule >> decide_tac) >>
  suspend "return"
QED

Resume dload_forward_window_clean[next]:
  rpt strip_tac >> gvs[] >>
  drule_all venomInstProofsTheory.step_preserves_control_flow >> strip_tac >>
  `lookup_block s.vs_current_bb fn.fn_blocks = SOME bb` by metis_tac[] >>
  rename1 `active_inst fn inst s` >>
  `ALL_DISTINCT (fn_labels fn)` by simp[fn_labels_def] >>
  `get_instruction bb s.vs_inst_idx = SOME inst` by
    (qpat_assum `active_inst fn inst s`
       (mp_then (Pos last) mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     simp[]) >>
  `a <= s.vs_inst_idx` by decide_tac >>
  `s.vs_inst_idx <= j` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> strip_tac
  >- suspend "copy"
  >- suspend "assign" >>
  decide_tac
QED

Resume dload_forward_window_clean[copy]:
  gvs[resolve_block_assigns_def] >>
  drule_all dload_forward_copy_clears >>
  disch_then (qspecl_then [`tn`, `SUC s'.vs_inst_idx`] strip_assume_tac) >>
  qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP dload_reached_resolver_prefix) >>
  simp[] >> strip_tac >>
  `eval_operand d s = eval_operand p s /\ eval_operand n s = eval_operand sz s` by
    (conj_tac >> first_x_assum irule >> gvs[resolve_block_assigns_def]) >>
  fs[memory_range_of_operands_def]
QED

Resume dload_forward_window_clean[assign]:
  drule_all dload_forward_resolve_snoc >> strip_tac >>
  drule_all dload_forward_assign_range >> simp[] >> disch_then kall_tac >>
  qpat_x_assum `!bb a j copy d src n p sz. _` irule >>
  qexistsl [`a`,`bb`,`copy`,`d`,`j`,`n`,`src`] >> simp[] >>
  `?input out. inst.inst_operands = [input] /\ inst.inst_outputs = [out]` by
    (qpat_x_assum `step_inst _ _ inst s = _` mp_tac >>
     simp[step_inst_non_invoke, step_inst_base_def, AllCaseEqs()] >> metis_tac[]) >>
  `!xs op. resolve_block_assigns (inst::xs) op =
    resolve_block_assigns xs (resolve_block_assigns [inst] op)` by
    (rpt gen_tac >>
     mp_tac (Q.INST [`xs` |-> `[inst]`, `ys` |-> `xs`]
       contextCodegenRelPropsTheory.resolve_block_assigns_copy_append) >>
     simp[]) >>
  qpat_x_assum `!xs op. resolve_block_assigns _ _ = _`
    (fn th => pure_once_rewrite_tac[GSYM th]) >>
  qpat_x_assum `REVERSE (TAKE _ _) = inst::_`
    (fn th => pure_once_rewrite_tac[GSYM th]) >>
  simp[]
QED

Resume dload_forward_window_clean[return]:
  rpt strip_tac >> gvs[] >>
  drule dload_backward_operand_return >> strip_tac >>
  `lookup_block f.cf_state.vs_current_bb f.cf_fn.fn_blocks = SOME bb` by metis_tac[] >>
  qpat_x_assum `frame_reachable _ _ _ _ _ _ _ _ _`
    (mp_tac o MATCH_MP dload_reached_resolver_prefix) >>
  simp[] >> strip_tac >>
  `ALL_DISTINCT (fn_labels f.cf_fn)` by simp[fn_labels_def] >>
  `get_instruction bb f.cf_state.vs_inst_idx = SOME f.cf_inst` by
    (qpat_assum `active_inst f.cf_fn f.cf_inst f.cf_state`
       (mp_then (Pos last) mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
     simp[]) >>
  `a <= f.cf_state.vs_inst_idx` by decide_tac >>
  `f.cf_state.vs_inst_idx <= j` by decide_tac >>
  drule_all revert_forward_pair_interval_opcode >> simp[]
QED

Finalise dload_forward_window_clean[local]

Theorem dload_forward_revert_clean:
  frame_reachable vs C stk PG G tn fn inst s /\
  ALL_DISTINCT (MAP (\bb. bb.bb_label) fn.fn_blocks) /\
  lookup_block s.vs_current_bb fn.fn_blocks = SOME bb /\
  get_instruction bb s.vs_inst_idx = SOME inst /\ revert_forward_pair bb a s.vs_inst_idx ==>
  DISJOINT (range_bytes (source_memory_read_ranges inst s)) tn.t_mem
Proof
  strip_tac >> drule dload_forward_window_clean >>
  qpat_assum `revert_forward_pair _ _ _` (mp_tac o REWRITE_RULE [revert_forward_pair_def]) >>
  strip_tac >> gvs[] >> strip_tac >>
  simp[source_memory_read_ranges_def] >>
  first_x_assum irule >> qexistsl [`a`,`inst1`,`p`,`s.vs_inst_idx`,`rds`,`src`] >> simp[]
QED

Theorem dload_normal_copied_safety:
  o1_ctx_shape C /\ EVERY fn_shape_ok C'.ctx_functions /\ ptr_discipline lo C vs /\
  EVERY (fn_ptr_ok P) C.ctx_functions /\
  frame_reachable vs C cs PG G tn f i s /\
  frame_reachable vs C' ds PH H un g i t /\
  dload_boundary_core fl lo fs
    (set (fn_ir_vars f) DIFF {v | retpc_var f v})
    (MAP (\c. set (fn_ir_vars c.cf_fn) DIFF {v | retpc_var c.cf_fn v}) cs)
    PG PH G H tn un s t cs ds /\
  dload_control_match q f g s t i [i] 0 /\ ir_supply_covers_fn q f /\
  (?q'. lower_dload_function_supply q f = (g,q')) /\
  i.inst_opcode <> DLOAD /\ i.inst_opcode <> DLOADBYTES ==>
  access_ok lo H g i t /\ taint_ok g un i t
Proof
  strip_tac >>
  drule_all ptr_discipline_reachable_safety >> strip_tac >>
  `MEM f C.ctx_functions /\ FDOM G SUBSET fn_pv P f` by
    (qpat_assum `frame_reachable vs C cs PG G tn f i s`
       (mp_tac o MATCH_MP frame_reachable_prov_supported) >>
     disch_then (qspec_then `P` mp_tac) >>
     impl_tac >- metis_tac[EVERY_MEM] >> simp[]) >>
  `fn_ptr_ok P f` by metis_tac[EVERY_MEM] >>
  `o1_fn_shape C f` by
    (qpat_x_assum `o1_ctx_shape C` mp_tac >>
     simp[o1_ctx_shape_def, EVERY_MEM] >> metis_tac[]) >>
  `MEM i (fn_insts f)` by
    (qpat_x_assum `dload_control_match _ _ _ _ _ _ _ _` mp_tac >>
     simp[dload_control_match_def, active_inst_def, fn_insts_def,
       fn_insts_blocks_MEM] >> metis_tac[EL_MEM]) >>
  drule dload_boundary_vars >> strip_tac >>
  drule dload_boundary_layout >> strip_tac >>
  drule dload_boundary_environment >> strip_tac >>
  `s.vs_labels = t.vs_labels` by
    (qpat_x_assum `dload_equal_environment s t` mp_tac >>
     rewrite_tac[dload_equal_environment_def] >>
     disch_then (mp_tac o AP_TERM ``\x:venom_state. x.vs_labels``) >> simp[]) >>
  conj_tac >- suspend "access" >> suspend "taint"
QED

Resume dload_normal_copied_safety[access]:
  `i.inst_opcode <> DRET` by
    (fs[o1_fn_shape_def, dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> metis_tac[]) >>
  Cases_on `MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET]`
  >- (gvs[MEM] >> simp[access_ok_def, source_memory_read_ranges_def,
        source_memory_write_ranges_def, mem_read_ops_def, mem_write_ops_def]) >>
  `!v. MEM (Var v) i.inst_operands ==>
     v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (`opaque_use_ok f` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
     rpt strip_tac >> drule_all dload_original_nonopaque_operands >> simp[]) >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
    fs[o1_fn_shape_def, fn_shape_ok_def, wf_function_def, fn_labels_def] >>
  `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by
    (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
     fs[fn_labels_def]) >>
  `!v. v IN FDOM H ==> lookup_var v t <> NONE` by
    (qpat_assum `frame_reachable vs C' ds PH H un g i t`
       (mp_tac o MATCH_MP dload_frame_prov_defined) >> simp[]) >>
  simp[access_ok_def] >> conj_tac
  >- (strip_tac >>
      conj_tac
      >- (rpt gen_tac >> strip_tac >> `~in_revert_forward f s` by
            metis_tac[dload_copied_forward_guard, MEM] >>
          drule_all dload_copied_write_range >> strip_tac >>
          fs[arithmeticTheory.ADD_COMM] >> metis_tac[]) >>
      rpt gen_tac >> strip_tac >> `~in_revert_forward f s` by
        metis_tac[dload_copied_forward_guard, MEM] >>
      drule_all dload_copied_read_range >> strip_tac >>
      fs[arithmeticTheory.ADD_COMM]) >>
  `t.vs_alloca_next <= fl` by
    (drule dload_boundary_memory >> simp[dload_memory_match_def]) >>
  rpt gen_tac >> strip_tac >> irule dload_copied_compare_access >>
  simp[] >> metis_tac[]
QED

Resume dload_normal_copied_safety[taint]:
  `EVERY fn_shape_ok C.ctx_functions` by
    (fs[o1_ctx_shape_def, EVERY_MEM, o1_fn_shape_def] >> metis_tac[]) >>
  `!v. retpc_var f v ==> op_taint tn (Var v) = {}` by
    (qpat_assum `frame_reachable vs C cs PG G tn f i s`
       (mp_tac o MATCH_MP dload_frame_retpc_clean) >> simp[]) >>
  `!v. retpc_var g v ==> op_taint un (Var v) = {}` by
    (qpat_assum `frame_reachable vs C' ds PH H un g i t`
       (mp_tac o MATCH_MP dload_frame_retpc_clean) >> simp[]) >>
  `retpc_var g = retpc_var f` by
    metis_tac[o1ContractLowerDloadTheory.lower_dload_function_supply_retpc_var] >>
  `!op. MEM op i.inst_operands ==> op_taint tn op = op_taint un op` by
    (rpt strip_tac >> Cases_on `op` >> simp[op_taint_def] >>
     rename1 `MEM (Var v) i.inst_operands` >>
     Cases_on `retpc_var f v`
     >- (fs[op_taint_def] >> metis_tac[]) >>
     `v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
       (simp[] >> metis_tac[lowerDloadPtrStaticTheory.fn_ir_vars_operand]) >>
     fs[dload_vars_match_def] >> metis_tac[]) >>
  `!b. i.inst_opcode = MUL /\ MEM b i.inst_operands /\
       op_taint tn b = {} ==> eval_operand b s = eval_operand b t` by
    (rpt strip_tac >>
     `opaque_use_ok f` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
     `!v. MEM (Var v) i.inst_operands ==>
        v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
       (rpt strip_tac >> irule dload_original_nonopaque_operands >>
        simp[] >> qexists `i` >> simp[MEM]) >>
     `op_prov G b = NONE` by
       (irule lowerDloadPtrScalarTheory.scalar_operand_no_prov >>
        simp[MEM] >> metis_tac[]) >>
     `eval_operand b s = NONE <=> eval_operand b t = NONE` by
       (irule dload_matched_operand_defined >> metis_tac[]) >>
     `!v. b = Var v ==>
        v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by metis_tac[] >>
     drule_all scalar_operand_equal >> simp[]) >>
  simp[taint_ok_def] >> conj_tac
  >- (rpt strip_tac >>
      `op_taint tn op <> {}` by metis_tac[] >>
      qpat_x_assum `taint_ok f tn i s` mp_tac >>
      simp[taint_ok_def] >> strip_tac >>
      qpat_x_assum `!a. MEM a i.inst_operands /\ op_taint tn a <> {} ==> _`
        (qspec_then `op` mp_tac) >> simp[] >>
      strip_tac >> gvs[] >> fs[MEM] >> metis_tac[]) >>
  suspend "memory"
QED

Resume dload_normal_copied_safety[memory]:
  rpt gen_tac >> strip_tac >>
  Cases_on `in_revert_forward f s`
  >- (`ALL_DISTINCT (MAP (\bb. bb.bb_label) f.fn_blocks)` by
        fs[o1_fn_shape_def, wf_function_def, fn_labels_def] >>
      `ALL_DISTINCT (MAP (\bb. bb.bb_label) g.fn_blocks)` by
        (drule o1ContractLowerDloadTheory.lower_dload_function_supply_labels >>
         fs[fn_labels_def]) >>
      `source_memory_read_ranges i t <> []` by (strip_tac >> gvs[]) >>
      `in_revert_forward g t` by metis_tac[dload_copied_forward_guard] >>
      `active_inst g i t` by
        (drule dload_control_match_boundary >> simp[]) >>
      qpat_x_assum `in_revert_forward g t` mp_tac >>
      simp[in_revert_forward_def] >> strip_tac >>
      `ALL_DISTINCT (fn_labels g)` by simp[fn_labels_def] >>
      `get_instruction bb t.vs_inst_idx = SOME i` by
        (qpat_assum `active_inst g i t`
           (mp_then (Pos last) mp_tac lowerDloadPtrRawReachableTheory.active_inst_block_lookup) >>
         simp[]) >>
      `?k. revert_forward_pair bb k t.vs_inst_idx` by
        (qpat_x_assum `revert_forward_at bb t.vs_inst_idx` mp_tac >>
         simp[revert_forward_at_def] >> rpt strip_tac
         >- (gvs[revert_forward_pair_def] >> gvs[source_memory_read_ranges_def]) >>
         metis_tac[]) >>
      `DISJOINT (range_bytes (source_memory_read_ranges i t)) un.t_mem` by
        (drule_all dload_forward_revert_clean >> simp[]) >>
      gvs[DISJOINT_DEF, EXTENSION, range_bytes_def] >> metis_tac[]) >>
  `i.inst_opcode <> DRET` by
    (fs[o1_fn_shape_def, dretDesugarDefsTheory.no_dret_def, EVERY_MEM] >> metis_tac[]) >>
  `~MEM i.inst_opcode [ASSIGN; PHI; RET; RETFMP; DRET]` by
    (strip_tac >> gvs[MEM, source_memory_read_ranges_def]) >>
  `!v. MEM (Var v) i.inst_operands ==>
     v IN (set (fn_ir_vars f) DIFF {v | retpc_var f v})` by
    (`opaque_use_ok f` by fs[o1_fn_shape_def, fn_shape_ok_def] >>
     rpt strip_tac >> drule_all dload_original_nonopaque_operands >> simp[]) >>
  `len <> 0` by decide_tac >>
  drule_all dload_copied_read_range >> strip_tac >>
  drule dload_boundary_memory >> strip_tac >>
  `?j. a <= j /\ j < a+len /\ j IN tn.t_mem` by
    (Cases_on `a = off /\ a+len <= lo`
     >- (`i' < lo` by decide_tac >>
         `i' IN tn.t_mem` by metis_tac[dload_memory_match_def] >>
         qexists `i'` >> simp[] >> decide_tac) >>
     Cases_on `a = off /\ fl <= a /\ a + len < dimword (:256)`
     >- (`fl <= i' /\ i' < dimword (:256)` by decide_tac >>
         `i' IN tn.t_mem` by metis_tac[dload_memory_match_def] >>
         qexists `i'` >> simp[] >> decide_tac) >>
     `?owner id b c n d. dload_live_site fs owner id b c n /\
        a=b+d /\ off=c+d /\ d+len<=n` by metis_tac[] >>
     `d + (i'-off) < n` by decide_tac >>
     `i' = c + (d + (i'-off))` by decide_tac >>
     `b + (d + (i'-off)) IN tn.t_mem` by
       metis_tac[dload_memory_match_def] >>
     qexists `b + (d + (i'-off))` >> simp[] >> decide_tac) >>
  qpat_x_assum `taint_ok f tn i s` mp_tac >>
  simp[taint_ok_def] >>
  strip_tac >>
  qpat_x_assum `!a n k. MEM (a,n) (source_memory_read_ranges i s) /\ _ ==> _`
    irule >>
  metis_tac[arithmeticTheory.ADD_COMM]
QED

Finalise dload_normal_copied_safety
