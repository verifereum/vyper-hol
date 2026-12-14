(* Source-derived assignment-order validation: frontend verdicts,
   supported-program boundaries, exact bytecode parity and interpreter results. *)
Theory evalAssignmentOrder
Ancestors
  vyperSmallStepCV
  vyperInterpreter vyperTypeSystem jsonToVyper
  supportedProgram supportedStmts
  vyperSmallStep vyperStorageBackend finite_map While alist byte integer_word option
Libs
  vyperCheckContractFrontendLib vyperCheckContractLib
  evalCompilerBytecodeLib finite_mapLib
  computeLib wordsLib cv_transLib

fun holbuild_extra_deps (_ : string list) = ()
val () = holbuild_extra_deps
  ["../assignment-order/oracle", "../assignment-order/sources",
   "../assignment-order/fixtures.txt", "../assignment-order/codegen-rejected"]
val () = computeLib.upd_compset add_finite_map_compset

fun source_fixture_input dir name = let
  val path = "../assignment-order/" ^ dir ^ "/" ^ name ^ ".json"
  val ast = JSONDecode.decodeFile jsonASTLib.annotated_ast path
  val layout = JSONDecode.decodeFile jsonASTLib.storage_layout path
in
  fn in_deploy => {in_deploy = in_deploy, address = ``0w : address``,
    annotated_ast = ast, storage_layout = layout}
end

fun define_source_fixture name (input : vyperCheckContractLib.check_input) = let
  val modules = #modules input
  val layouts = #layouts input
  val lookup = EVAL ``ALOOKUP ^modules NONE``
  val program = optionSyntax.dest_some (rhs (concl lookup))
  fun define suffix tm = let
    val def = new_definition (name ^ suffix ^ "_def",
      mk_eq (mk_var (name ^ suffix, type_of tm), tm))
    val () = computeLib.add_persistent_funs [name ^ suffix ^ "_def"]
    val () = cv_auto_trans def
  in def end
  val _ = define "_source_program" program
  val _ = define "_source_context"
    ``empty_evaluation_context with
      <|sources := [(0w, ^modules)]; layouts := ^layouts|>``
in () end

fun define_source_fixture_in dir name = let
  val source = source_fixture_input dir name
  val checked = vyperCheckContractFrontendLib.check_contract_result (source false)
  val deploy = vyperCheckContractFrontendLib.check_contract_result (source true)
  val () = define_source_fixture name (#input checked)
  val _ = save_thm (name ^ "_frontend_checked", #theorem checked)
  val _ = save_thm (name ^ "_frontend_checked_deploy", #theorem deploy)
in () end

fun define_rejected_memory_fixture name = let
  val source = source_fixture_input "codegen-rejected" name
  val runtime = vyperCheckContractFrontendLib.prepare_check_input (source false)
  val deploy = vyperCheckContractFrontendLib.prepare_check_input (source true)
  val () = define_source_fixture name runtime
  fun save_rejection suffix input = let
    val term = vyperCheckContractLib.mk_check_contract input
    val theorem = vyperCheckContractLib.check_contract_conv term
    val theorem_name = name ^ suffix
  in
    if optionSyntax.is_none (rhs (concl theorem))
    then ignore (save_thm (theorem_name, theorem))
    else raise Fail (theorem_name ^ ": expected check_contract = NONE")
  end
in
  save_rejection "_frontend_rejected" runtime;
  save_rejection "_frontend_rejected_deploy" deploy
end;

val fixture_names =
  evalCompilerBytecodeLib.read_all "../assignment-order/fixtures.txt"
  |> String.tokens (fn c => c = #"\n" orelse c = #"\r")
  |> List.map evalCompilerBytecodeLib.strip_comment
  |> List.filter (fn name => name <> "");
val () = List.app (define_source_fixture_in "oracle") fixture_names;
val () = define_source_fixture_in "codegen-rejected" "aug_storage_shrink";
val () = List.app define_rejected_memory_fixture
  ["aug_memory_shrink", "aug_memory_shrink_append"];

Definition assignment_empty_state_def:
  assignment_empty_state = empty_state with scopes := [FEMPTY]
End
val () = cv_auto_trans assignment_empty_state_def;

val () = computeLib.upd_compset (computeLib.add_thms [fmap_to_alist_FEMPTY, i2w_pos]);

Theorem flat_tuple_assignment_supported:
  supported_stmt []
    [("x",BaseT (UintT 256)); ("y",BaseT (UintT 256));
     ("pair",TupleT [BaseT (UintT 256); BaseT (UintT 256)])]
    (Assign (TupleTarget [BaseTarget (NameTarget "x"); BaseTarget (NameTarget "y")])
      (Name (TupleT [BaseT (UintT 256); BaseT (UintT 256)]) "pair"))
Proof
  EVAL_TAC
QED

Theorem assignment_cont_pre[cv_pre]:
  cont_pre (eval_stmts_cps cx ss st DoneK)
Proof
  rw[cont_pre_IS_SOME_cont] >>
  qspecl_then [`cx`,`ss`,`st`,`DoneK`] mp_tac (cj 2 eval_cps_eq) >>
  rw[cont_def] >> CASE_TAC >> CASE_TAC >> gvs[] >>
  rw[Once OWHILE_THM]
QED

Definition assignment_run_def:
  assignment_run cx program st =
    eval_stmts cx
      (case lookup_function NONE "f" External program of
       | SOME (_,_,_,_,_,ss) => ss
       | NONE => []) st
End
val () = cv_auto_trans (REWRITE_RULE [eval_stmts_eq_cont_cps] assignment_run_def);

Definition assignment_slot_def:
  assignment_slot cx st (slot:bytes32) =
    case get_storage_backend cx F st of
    | (INL storage,_) => lookup_storage slot storage
    | (INR _,_) => 0w
End
val () = cv_auto_trans assignment_slot_def;

Theorem assignment_rhs_side_effect_precedes_target:
  let (res,st) = assignment_run x04_assign_sideeffect_order_source_context
        x04_assign_sideeffect_order_source_program assignment_empty_state in
  res = INL () /\ assignment_slot x04_assign_sideeffect_order_source_context st 0w = 2w /\
  assignment_slot x04_assign_sideeffect_order_source_context st
    92458281274488595289803937127152923398167637295201432141969818930235769911599w = 0w /\
  assignment_slot x04_assign_sideeffect_order_source_context st
    105409183525425523237923285454331214386340807945685310246717412709691342439136w = 1w
Proof
  CONV_TAC cv_eval
QED

Theorem assignment_storage_read_precedes_target_effects:
  let (res,st) = assignment_run assign_delayed_storage_read_source_context
        assign_delayed_storage_read_source_program assignment_empty_state in
  res = INL () /\ assignment_slot assign_delayed_storage_read_source_context st 0w = 1w /\
  assignment_slot assign_delayed_storage_read_source_context st
    92458281274488595289803937127152923398167637295201432141969818930235769911599w = 0w
Proof
  CONV_TAC cv_eval
QED

Theorem assignment_popped_element_remains_readable:
  FST (assignment_run assign_delayed_popped_read_source_context
    assign_delayed_popped_read_source_program assignment_empty_state) =
  INR (ReturnException (IntV 5))
Proof
  CONV_TAC cv_eval
QED

Theorem assignment_nested_pop_reads_prior_snapshot:
  let (res,st) = assignment_run assign_nested_popped_read_source_context
        assign_nested_popped_read_source_program assignment_empty_state in
  res = INL () /\
  assignment_slot assign_nested_popped_read_source_context st
    24465873643947496235832446106509767096567058095563226156125564318740882468607w = 2w /\
  assignment_slot assign_nested_popped_read_source_context st
    24465873643947496235832446106509767096567058095563226156125564318740882468608w = 1w /\
  assignment_slot assign_nested_popped_read_source_context st
    24465873643947496235832446106509767096567058095563226156125564318740882468609w = 2w
Proof
  CONV_TAC cv_eval
QED

Theorem augmented_assignment_reads_before_rhs:
  let (res,st) = assignment_run g19_aug_rhs_modifies_target_source_context
        g19_aug_rhs_modifies_target_source_program assignment_empty_state in
  res = INL () /\ assignment_slot g19_aug_rhs_modifies_target_source_context st 0w = 1w
Proof
  CONV_TAC cv_eval
QED

Theorem augmented_storage_write_retains_resolved_slot:
  let initial = SND (set_storage_backend aug_storage_shrink_source_context F
        (update_storage 0w 1w (update_storage 1w 5w empty_storage)) assignment_empty_state) in
  let (res,st) = assignment_run aug_storage_shrink_source_context
        aug_storage_shrink_source_program initial in
  res = INL () /\ assignment_slot aug_storage_shrink_source_context st 0w = 0w /\
  assignment_slot aug_storage_shrink_source_context st 1w = 10w
Proof
  CONV_TAC cv_eval
QED

Theorem augmented_memory_shrink_faults_after_pop:
  ?st.
    assignment_run aug_memory_shrink_source_context
      aug_memory_shrink_source_program assignment_empty_state =
        (INR (Error (RuntimeError "assign_subscripts array_index")), st) /\
    OPTION_MAP (\e. e.value) (lookup_scopes "d" st.scopes) =
      SOME (ArrayV (DynArrayV []))
Proof
  CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV cv_eval))) >> simp[] >>
  EVAL_TAC >> simp[]
QED

Theorem augmented_memory_shrink_fault_prevents_append:
  ?st.
    assignment_run aug_memory_shrink_append_source_context
      aug_memory_shrink_append_source_program assignment_empty_state =
        (INR (Error (RuntimeError "assign_subscripts array_index")), st) /\
    OPTION_MAP (\e. e.value) (lookup_scopes "d" st.scopes) =
      SOME (ArrayV (DynArrayV []))
Proof
  CONV_TAC (BINDER_CONV (LAND_CONV (LAND_CONV cv_eval))) >> simp[] >>
  EVAL_TAC >> simp[]
QED

Definition assignment_pop_argument_state_def:
  assignment_pop_argument_state =
    SND (push_scope_with_var "a" (BaseTV (UintT 256)) (IntV 5) assignment_empty_state)
End
val () = cv_auto_trans assignment_pop_argument_state_def;

Theorem assignment_pop_precedes_target_bounds_check:
  FST (assignment_run x03_assign_elem_from_pop_source_context
    x03_assign_elem_from_pop_source_program assignment_pop_argument_state) =
    INR (Error (RuntimeError "evaluate_subscripts array_index"))
Proof
  CONV_TAC cv_eval
QED
