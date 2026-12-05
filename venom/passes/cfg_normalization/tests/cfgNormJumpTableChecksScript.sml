Theory cfgNormJumpTableChecks
Ancestors
  venomFnScheduleRunner venomPassSchedule venomCompilerTypes venomInst
  simplifyCfgCompute cfgNormDefs cfgTransform irSupply
  venomExecSemantics venomState finite_map alist integer_word
Libs
  wordsLib finite_mapLib

val () = computeLib.upd_compset finite_mapLib.add_finite_map_compset
val () = computeLib.upd_compset (computeLib.add_thms
  [alistTheory.fmap_to_alist_FEMPTY, integer_wordTheory.i2w_pos,
   remove_unreachable_blocks_compute])

Definition jump_table_order_fn_def:
  jump_table_order_fn shared =
    mk_raw_function "main"
      ([<| bb_label := "main"; bb_instructions :=
           [mk_inst 0 ASSIGN [Lit 1w] ["%1"];
            mk_inst 1 ASSIGN [Lit 2w] ["%2"];
            mk_inst 2 ASSIGN [Lit 3w] ["%3"];
            mk_inst 3 JNZ [Var "%1"; Label "B1"; Label "B2"] []] |>;
        <| bb_label := "B1"; bb_instructions :=
           [mk_inst 4 DLOAD [Label "table1"] ["%4"];
            mk_inst 5 DJMP [Var "%4"; Label "L0"; Label "L_exit"] []] |>;
        <| bb_label := "L0"; bb_instructions :=
           [mk_inst 6 JMP [Label "L1"] []] |>;
        <| bb_label := "B2"; bb_instructions :=
           [mk_inst 7 DLOAD [Label "table2"] ["%5"];
            mk_inst 8 DJMP
              [Var "%5"; Label "L1"; Label (if shared then "L_exit" else "L_exit2")]
              []] |>;
        <| bb_label := "L1"; bb_instructions :=
           [mk_inst 9 PHI [Label "L0"; Var "%2"; Label "B2"; Var "%3"] ["%6"];
            mk_inst 10 MSTORE [Var "%6"; Lit 0w] [];
            mk_inst 11 STOP [] []] |>;
        <| bb_label := "L_exit"; bb_instructions := [mk_inst 12 STOP [] []] |>] ++
       if shared then [] else
         [<| bb_label := "L_exit2"; bb_instructions := [mk_inst 13 STOP [] []] |>])
End

Definition jump_table_order_unit_def:
  jump_table_order_unit shared =
    <| cu_context := mk_venom_context [jump_table_order_fn shared] (SOME "main");
       cu_data_segment :=
         [<| ds_label := "table1"; ds_items := [DataLabel "L0"] |>;
          <| ds_label := "table2"; ds_items := [DataLabel "L1"] |>] |>
End

Definition jump_table_order_result_def:
  jump_table_order_result shared =
    case build_fn_pass_pipeline
           [CFP_Simple VP_MakeSSA; CFP_Simple VP_CFGNormalization;
            CFP_Simple VP_SimplifyCFG] of
      NONE => NONE
    | SOME passes =>
        case run_fn_schedule
               <| rpol_target := K T; rpol_frontend_dispatch := Linear;
                  rpol_final_assembly := FAP_Optimize |>
               passes "main" (jump_table_order_unit shared) of
          NONE => NONE
        | SOME (out, _) =>
            SOME (MAP (\section. section.ds_items) out.cu_data_segment,
                  MAP (\inst. inst.inst_operands)
                    (FILTER (\inst. inst.inst_opcode = DJMP)
                      (fn_insts (HD out.cu_context.ctx_functions))))
End

Theorem shared_exit_schedule_panics:
  jump_table_order_result T = NONE /\
  cfg_norm_function_supply (init_ir_supply (jump_table_order_unit T))
    (jump_table_order_fn T) = NONE
Proof
  EVAL_TAC
QED

(* The patched Python schedule gives [L1, B2_split_L1].
   Applying the global map first gave [formal_label_0, formal_label_0]. *)
Theorem jump_table_updates_follow_pass_order:
  jump_table_order_result F =
    SOME ([[DataLabel "L1"]; [DataLabel "formal_label_0"]],
          [[Var "%4"; Label "L1"; Label "L_exit"];
           [Var "%5"; Label "formal_label_0"; Label "L_exit2"]])
Proof
  EVAL_TAC
QED

Definition cfg_norm_fanout_fn_def:
  cfg_norm_fanout_fn =
    mk_raw_function "main"
      (<| bb_label := "main"; bb_instructions :=
           [mk_inst 0 DLOAD [Label "table"] ["%1"];
            mk_inst 1 DJMP (Var "%1" ::
              MAP Label ["B0";"B1";"B2";"B3";"B4";"B5";"B6"]) []] |> ::
       MAP (\(id,src,dst1,dst2).
         <| bb_label := src; bb_instructions :=
              [mk_inst id JNZ [Var "%1"; Label dst1; Label dst2] []] |>)
       [(2,"B0","B1","B2"); (3,"B1","B2","B3"); (4,"B2","B3","B4");
        (5,"B3","B4","B5"); (6,"B4","B5","B6"); (7,"B5","B6","B0");
        (8,"B6","B0","B1")])
End

Definition cfg_norm_fanout_supply_def:
  cfg_norm_fanout_supply =
    init_ir_supply
      <| cu_context := mk_venom_context [cfg_norm_fanout_fn] (SOME "main");
         cu_data_segment :=
           [<| ds_label := "table";
               ds_items := MAP DataLabel ["B0";"B1";"B2";"B3";"B4";"B5";"B6"]
            |>] |>
End

Definition cfg_norm_fanout_result_def:
  cfg_norm_fanout_result =
    OPTION_MAP (\(out,rels,_).
      (MAP (\split.
         (MAP (\pred. pred.bb_label) (block_preds out split.bb_label), bb_succs split))
         (DROP 8 out.fn_blocks),
       MAP FST rels,
       MAP SND rels = MAP (\bb. bb.bb_label) (TAKE 7 (DROP 8 out.fn_blocks))))
      (cfg_norm_function_supply cfg_norm_fanout_supply cfg_norm_fanout_fn)
End

Theorem cfg_norm_splits_each_target_in_round_order:
  cfg_norm_fanout_result =
    SOME ([ (["main"],["B0"]); (["main"],["B1"]); (["main"],["B2"]);
            (["main"],["B3"]); (["main"],["B4"]); (["main"],["B5"]);
            (["main"],["B6"]);
            (["B5"],["B0"]); (["B0"],["B1"]); (["B0"],["B2"]);
            (["B1"],["B3"]); (["B2"],["B4"]); (["B3"],["B5"]);
            (["B4"],["B6"]);
            (["B6"],["B0"]); (["B6"],["B1"]); (["B1"],["B2"]);
            (["B2"],["B3"]); (["B3"],["B4"]); (["B4"],["B5"]);
            (["B5"],["B6"]) ],
          ["B0";"B1";"B2";"B3";"B4";"B5";"B6"], T)
Proof
  EVAL_TAC
QED

Theorem cfg_norm_exhausted_rounds_fail:
  cfg_norm_iter_supply 3 cfg_norm_fanout_supply cfg_norm_fanout_fn = NONE /\
  IS_SOME (cfg_norm_iter_supply 4 cfg_norm_fanout_supply cfg_norm_fanout_fn)
Proof
  EVAL_TAC
QED

Theorem djmp_uses_listed_code_address:
  step_inst_base (mk_inst 0 DJMP [Lit 19w; Label "near"; Label "far"] [])
    ((init_venom_state "entry") with vs_labels :=
      FEMPTY |+ ("near",7w) |+ ("far",19w)) =
  OK (jump_to "far" ((init_venom_state "entry") with vs_labels :=
    FEMPTY |+ ("near",7w) |+ ("far",19w)))
Proof
  simp[step_inst_base_opcode_eqs, mk_inst_def, eval_operand_def,
       extract_labels_def, resolve_label_addr_def] >>
  sg `{lbl | FLOOKUP (FEMPTY |+ ("near",7w) |+ ("far",19w)) lbl =
             SOME (19w:bytes32)} = {"far"}`
  >- (simp[pred_setTheory.EXTENSION, FLOOKUP_UPDATE, AllCaseEqs()] >>
      EVAL_TAC) >>
  simp[pred_setTheory.SING_DEF, pred_setTheory.CHOICE_SING]
QED
