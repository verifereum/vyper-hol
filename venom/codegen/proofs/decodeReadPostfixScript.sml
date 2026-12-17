Theory decodeReadPostfix
Ancestors
  deepInstSim genFrameSim asmFrame asmSem frameRel frameViewFacts planEmissionProps
  codegenRel planExec stackPlanGen stackModel venomState venomInst list

Theorem decode_read_postfix:
  fn_frame_inv ctx cpl lo fn ra rest mem0 ps u a /\
  MEM r cpl.cp_regions /\ r.sr_fn_name = fn.fn_name /\
  r.sr_spill_base <= final.ps_alloc.sa_spill_base /\
  final.ps_alloc.sa_next_offset <= r.sr_spill_end /\
  inst.inst_outputs = [out] /\ ~retpc_var fn out /\
  stack_get_depth (Var out) emitted.ps_stack = SOME 0 /\
  spill_alloc_layout_wf emitted.ps_alloc emitted.ps_spilled /\
  (if inst.inst_outputs = [] \/ halting then ([],emitted)
   else popmany_plan (MAP Var (FILTER (\x. ~MEM x live) inst.inst_outputs)) emitted) =
    (popops,popped) /\
  (if FILTER (\x. MEM x live) inst.inst_outputs = [] then ([],popped)
   else optimistic_swap_plan dfg inst live next_term popped) = (optops,tail) /\
  final = release_dead_spills live tail /\
  EVERY (\s. case s of SOSpill off => off < dimword (:256)
          | SORestore off => off < dimword (:256) | _ => T) optops /\
  post = execute_plan cpl.cp_initial_fmp (popops ++ optops) /\
  asm_block_at prog loaded.as_pc post /\
  venom_asm_rel lo emitted
    (update_var out w (frame_view fn ra u with vs_memory := a.as_memory)) loaded ==>
  ?b. asm_steps lo o2pc prog (LENGTH post) (loaded with as_stack := loaded.as_stack ++ rest) =
        AsmOK b /\
      b.as_pc = loaded.as_pc + LENGTH post /\
      fn_frame_inv ctx cpl lo fn ra rest mem0 final (update_var out w u) b /\
      create_safe_prefix lo o2pc prog (LENGTH post)
        (loaded with as_stack := loaded.as_stack ++ rest)
Proof
  disch_then (map_every assume_tac o CONJUNCTS) >>
  `LENGTH inst.inst_outputs <= 1 /\
    (!x. inst.inst_outputs = [x] ==> stack_get_depth (Var x) emitted.ps_stack = SOME 0)` by simp[] >>
  qpat_x_assum `post = _` SUBST_ALL_TAC >>
  drule_all regular_generated_postfix_sim_numeric >>
  disch_then (qspec_then `o2pc` (qx_choose_then `finished` strip_assume_tac)) >>
  qexists_tac `finished with as_stack := finished.as_stack ++ rest` >>
  conj_tac >- (irule (SIMP_RULE (srw_ss()) [asm_state_component_equality]
    (Q.INST [`top` |-> `s.as_stack`] (SPEC_ALL asm_steps_frame))) >>
    first_assum ACCEPT_TAC) >>
  conj_tac >- simp[] >>
  conj_tac
  >- (`update_var out w (frame_view fn ra u with vs_memory := a.as_memory) =
         frame_view fn ra (update_var out w u) with vs_memory := a.as_memory` by
        simp[frame_view_update_var, update_var_def, venom_state_component_equality] >>
      `~(update_var out w u).vs_halted /\ n2w cpl.cp_initial_fmp = (update_var out w u).vs_initial_fmp` by
        fs[fn_frame_inv_def, update_var_def] >>
      irule frame_local_result >> simp[] >> conj_tac
      >- (qexists_tac `r` >> gvs[]) >>
      qexistsl_tac [`a`, `a.as_memory`, `ps`, `u`] >>
      qpat_assum `update_var out w _ = _` (pure_rewrite_tac o single o SYM) >>
      gvs[update_var_def]) >>
  `EVERY plan_admin_op (popops ++ optops)` by
    (simp[EVERY_APPEND] >> conj_tac
     >- (Cases_on `halting` >> gvs[] >> metis_tac[popmany_plan_admin]) >>
     Cases_on `MEM out live` >> gvs[] >> metis_tac[optimistic_swap_plan_admin]) >>
  irule plan_admin_create_safe_prefix >>
  qexistsl_tac [`cpl.cp_initial_fmp`, `popops ++ optops`] >> simp[]
QED
