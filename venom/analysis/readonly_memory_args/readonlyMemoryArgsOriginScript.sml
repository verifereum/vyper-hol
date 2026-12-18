(* Syntactic parameter origins; no assertion about runtime provenance. *)
Theory readonlyMemoryArgsOrigin
Ancestors
  readonlyMemoryArgsSound readonlyMemoryArgsDefs list rich_list finite_map pred_set
  venomInst venomFnInstsProofs venomWf pointerConfinedDefs combin

Triviality fn_var_defs_add_outputs:
  !outs m v inst.
    (case FLOOKUP
       (FOLDL (\fm out.
         fm |+ (out, (case FLOOKUP fm out of SOME l => l | NONE => []) ++ [inst]))
         m outs) v of SOME l => l | NONE => []) =
    (case FLOOKUP m v of SOME l => l | NONE => []) ++
    MAP (K inst) (FILTER ($= v) outs)
Proof
  Induct >> simp[] >> rpt gen_tac >>
  simp[FLOOKUP_UPDATE] >>
  Cases_on `h = v` >> simp[APPEND_ASSOC] >>
  Cases_on `FLOOKUP m v` >> simp[]
QED

Triviality fn_var_defs_add_insts:
  !insts m v.
    (case FLOOKUP
       (FOLDL (\fm inst.
         FOLDL (\fm out.
           fm |+ (out, (case FLOOKUP fm out of SOME l => l | NONE => []) ++ [inst]))
           fm inst.inst_outputs)
         m insts) v of SOME l => l | NONE => []) =
    (case FLOOKUP m v of SOME l => l | NONE => []) ++
    FLAT (MAP (\inst. MAP (K inst) (FILTER ($= v) inst.inst_outputs)) insts)
Proof
  Induct >> simp[fn_var_defs_add_outputs, APPEND_ASSOC]
QED

Theorem fn_var_defs_producers:
  (case FLOOKUP (fn_var_defs fn) v of SOME l => l | NONE => []) =
  FLAT (MAP (\inst. MAP (K inst) (FILTER ($= v) inst.inst_outputs)) (fn_insts fn))
Proof
  simp[fn_var_defs_def, fn_insts_def, fn_insts_blocks_flat, fn_var_defs_add_insts]
QED

Theorem fn_var_defs_mem:
  MEM inst (fn_insts fn) /\ MEM v inst.inst_outputs ==>
  ?insts. FLOOKUP (fn_var_defs fn) v = SOME insts /\ MEM inst insts
Proof
  strip_tac >>
  `MEM inst (FLAT (MAP (\i. MAP (K i) (FILTER ($= v) i.inst_outputs))
                       (fn_insts fn)))`
    by simp[MEM_FLAT, MEM_MAP, PULL_EXISTS, MEM_FILTER] >>
  pop_assum mp_tac >> simp[GSYM fn_var_defs_producers] >>
  Cases_on `FLOOKUP (fn_var_defs fn) v` >> simp[]
QED

Inductive rma_origin:
  (!defs param_idx p k insts.
    FLOOKUP param_idx p = SOME k /\ FLOOKUP defs p = SOME insts /\
    EXISTS (\inst. inst.inst_opcode = PARAM) insts ==>
    rma_origin defs param_idx p k) /\
  (!defs param_idx v w insts inst k.
    FLOOKUP defs v = SOME insts /\ MEM inst insts /\
    MEM w (root_from_inst_ops inst) /\ rma_origin defs param_idx w k ==>
    rma_origin defs param_idx v k)
End

Theorem rma_origin_path:
  !defs param_idx v k. rma_origin defs param_idx v k ==>
    ?path. path <> [] /\ HD path = v /\
      FLOOKUP param_idx (LAST path) = SOME k /\
      (?insts. FLOOKUP defs (LAST path) = SOME insts /\
               EXISTS (\inst. inst.inst_opcode = PARAM) insts) /\
      (!j. SUC j < LENGTH path ==>
        ?insts inst. FLOOKUP defs (EL j path) = SOME insts /\
                     MEM inst insts /\
                     MEM (EL (SUC j) path) (root_from_inst_ops inst))
Proof
  ho_match_mp_tac rma_origin_ind >> rpt conj_tac >> rpt gen_tac >> strip_tac
  >- (rename1 `FLOOKUP param_idx p = SOME k` >>
      qexists_tac `[p]` >> simp[] >> metis_tac[]) >>
  Cases_on `path` >> gvs[] >>
  rename1 `FLOOKUP param_idx (LAST (w::ws)) = SOME k` >>
  qexists_tac `v::w::ws` >> simp[] >>
  Cases >> simp[] >> metis_tac[]
QED

Theorem rma_origin_root_param_indices:
  !defs param_idx v k n visited.
    rma_origin defs param_idx v k /\ k < n ==>
    k IN root_param_indices defs param_idx n visited v
Proof
  rpt strip_tac >> drule rma_origin_path >> strip_tac >>
  qpat_x_assum `HD path = v` (SUBST_ALL_TAC o SYM) >>
  irule root_param_indices_path >> simp[] >> metis_tac[]
QED

Theorem rma_origin_root_param_indices_op:
  !defs param_idx v k n visited.
    rma_origin defs param_idx v k /\ k < n ==>
    k IN root_param_indices_op defs param_idx n visited (Var v)
Proof
  simp[root_param_indices_op_def, rma_origin_root_param_indices]
QED

Theorem root_from_inst_ops_assign:
  !inst v. inst.inst_opcode = ASSIGN /\ inst.inst_operands = [Var v] ==>
    MEM v (root_from_inst_ops inst)
Proof
  simp[root_from_inst_ops_def]
QED

Theorem root_from_inst_ops_phi_add:
  !inst v. (inst.inst_opcode = PHI \/ inst.inst_opcode = ADD) /\
    MEM (Var v) inst.inst_operands ==> MEM v (root_from_inst_ops inst)
Proof
  rpt strip_tac >> simp[root_from_inst_ops_def, MEM_FLAT, MEM_MAP] >>
  qexists_tac `[v]` >> simp[] >> qexists_tac `Var v` >> simp[]
QED

Theorem root_from_inst_ops_sub:
  !inst a b v. inst.inst_opcode = SUB /\ inst.inst_operands = [b;a] /\
    (a = Var v \/ b = Var v) ==> MEM v (root_from_inst_ops inst)
Proof
  rpt strip_tac >> gvs[root_from_inst_ops_def] >>
  Cases_on `a` >> Cases_on `b` >> simp[]
QED

Theorem root_from_inst_ops_pointer_preserving:
  !inst u. inst_wf inst /\ is_pointer_preserving_op inst.inst_opcode /\
    MEM (Var u) inst.inst_operands ==> MEM u (root_from_inst_ops inst)
Proof
  rpt strip_tac >>
  Cases_on `inst.inst_opcode` >>
  gvs[is_pointer_preserving_op_def, inst_wf_def] >>
  gvs[LENGTH_EQ_NUM_compute] >>
  gvs[root_from_inst_ops_def, MEM_FLAT, MEM_MAP] >>
  qexists_tac `[u]` >> simp[] >> qexists_tac `Var u` >> simp[]
QED
