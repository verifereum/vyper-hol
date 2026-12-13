structure constantFoldingEvalLib : sig
  val lower_runtime : Term.term -> Thm.thm
  val runtime_pipeline : Thm.thm -> Thm.thm
  val compile : Thm.thm list -> Conv.conv
end =
struct

open HolKernel boolLib bossLib
open compileVyperTheory venomPipelineDriverTheory codegenTheory

val option_branch = FIRST_CONV (map REWR_CONV (BODY_CONJUNCTS optionTheory.option_case_def))
val bool_branch = FIRST_CONV (map REWR_CONV (BODY_CONJUNCTS COND_CLAUSES))
val weak = evalCompilerBytecodeLib.weak_eval

fun policy () = optionSyntax.dest_some (rhs (concl
  (weak ``resolve_o1_policy (o1_policy all_capabilities)``)))

fun lower_runtime tops =
  let val resolved = policy ()
  in weak ``lower_vyper_runtime_unit ^tops ^resolved`` end

fun runtime_pipeline lowering =
  let
    val resolved = policy ()
    val unit = optionSyntax.dest_some (rhs (concl lowering))
  in
    weak ``run_venom_pipeline (K T) (K T) (K T) ^resolved o1_pipeline_spec ^unit``
  end

fun compile stages =
  let
    fun reduce tm =
      let val operator = fst (strip_comb tm)
      in
        if optionSyntax.is_option_case tm then
          (RATOR_CONV (RATOR_CONV (RAND_CONV reduce)) THENC option_branch THENC
           TRY_CONV BETA_CONV THENC reduce) tm
        else if boolSyntax.is_cond tm then
          (RATOR_CONV (RATOR_CONV (RAND_CONV weak)) THENC bool_branch THENC reduce) tm
        else if is_abs operator then
          (REDEPTH_CONV BETA_CONV THENC reduce) tm
        else if same_const operator ``checked_unit_pipeline`` then
          (REWR_CONV checked_unit_pipeline_def THENC reduce) tm
        else
          FIRST_CONV (map REWR_CONV stages @ [weak]) tm
      end
  in REWR_CONV compile_vyper_def THENC REWR_CONV compile_vyper_with_def THENC reduce end

end
