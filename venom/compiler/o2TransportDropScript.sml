Theory o2TransportDrop
Ancestors
  o2TransportDriver o2RemoveUnusedDropRelation o1LowerDloadOccurrence o1LowerDloadRelocationKernel irSupply contextCodegenRel ptrDiscipline venomState venomInst finite_map list pred_set

Definition drop_site_reloc_def:
  drop_site_reloc (sites : (num # num) |-> (num # num # num)) h p =
    case h of
      SOME id => (case FLOOKUP sites id of SOME (b,c,z) => SOME (c,z) | NONE => p)
    | NONE => p
End

Definition drop_ghosts_def:
  drop_ghosts lo fl sites target HP H PG G tn PG' G' tn' <=>
    PG' = GENLIST (\k. drop_site_reloc sites
                         (if k < LENGTH HP then EL k HP else NONE) (EL k PG))
                  (LENGTH PG) /\
    (!v. FLOOKUP G' v =
           if MEM v (fn_ir_vars target)
           then drop_site_reloc sites (FLOOKUP H v) (FLOOKUP G v) else NONE) /\
    tn'.t_var = DRESTRICT tn.t_var (set (fn_ir_vars target)) /\
    (!i. i < lo \/ fl <= i ==> (i IN tn'.t_mem <=> i IN tn.t_mem)) /\
    (!id b c z k. FLOOKUP sites id = SOME (b,c,z) /\ k < z ==>
       (c + k IN tn'.t_mem <=> b + k IN tn.t_mem)) /\
    tn'.t_stor = tn.t_stor /\ tn'.t_trans = tn.t_trans /\ tn'.t_imm = tn.t_imm
End

Definition drop_saved_frames_def:
  drop_saved_frames C' lo fl sites U stk stk' <=>
    LENGTH stk' = LENGTH stk /\ LENGTH U = LENGTH stk /\
    !k. k < LENGTH stk ==>
      lookup_function (EL k stk).cf_fn.fn_name C'.ctx_functions =
        SOME (EL k stk').cf_fn /\
      (EL k stk').cf_inst = (EL k stk).cf_inst /\
      drop_ghosts lo fl sites (EL k stk').cf_fn (EL k U).of_params (EL k U).of_prov
        (EL k stk).cf_params (EL k stk).cf_prov
        (entry_taint with t_var := (EL k stk).cf_tvar)
        (EL k stk').cf_params (EL k stk').cf_prov
        (entry_taint with t_var := (EL k stk').cf_tvar)
End

Definition drop_pair_def:
  drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    lookup_function func.fn_name C'.ctx_functions = SOME target /\
    inst = j /\ active_inst target j t /\
    ?n a U B HP H sites.
      drop_boundary vs C C' lo D stk PG G tn func inst s t
        n a U B HP H sites (MAP (\f. f.cf_state) stk') /\
      drop_ghosts lo (dyn_floor C vs) sites target HP H PG G tn PG' G' tn' /\
      drop_saved_frames C' lo (dyn_floor C vs) sites U stk stk'
End

Definition drop_revert_tail_def:
  drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    ?bb b e p src rds m0 tm0.
      lookup_block t.vs_current_bb target.fn_blocks = SOME bb /\
      revert_forward_pair bb b e /\ b < t.vs_inst_idx /\ t.vs_inst_idx <= e /\
      (EL b bb.bb_instructions).inst_operands = [p; src; rds] /\
      drop_pair vs C C' lo D stk PG G tn func inst s
        stk' PG' G' (tn' with t_mem := tm0) target j (t with vs_memory := m0) /\
      DISJOINT (range_bytes (memory_range_of_operands p rds t)) tn'.t_mem /\
      !i. i NOTIN range_bytes (memory_range_of_operands p rds t) /\
          i NOTIN range_bytes (memory_range_of_operands p rds s) ==>
        (i IN tm0 <=> i IN tn'.t_mem) /\
        (i < LENGTH t.vs_memory ==> i < LENGTH m0 /\ EL i m0 = EL i t.vs_memory)
End

Definition drop_rel_def:
  drop_rel vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t <=>
    drop_pair vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t \/
    drop_revert_tail vs C C' lo D stk PG G tn func inst s stk' PG' G' tn' target j t
End
