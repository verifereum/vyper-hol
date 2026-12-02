(*
 * The O1 contract theorems proved one pass run at a time, stated with
 * o1PassContract's contract, each an alias of its pass theory's proof:
 * the pre-walk runs of SimplifyCFG and DretDesugar, both MakeSSA runs,
 * LowerDload, SimplifyCFG, SUE and CFG normalization.  o1PipelineCompose
 * composes them, with the runs it proves in place, into S4 and S6.
 *
 * Each holds for every dead-byte set D (free in the statements).  A pass
 * that keeps every byte proves the exact simulation and lifts it with
 * unit_result_rel_dead_result_rel.
 *)
Theory o1ContractTheorems
Ancestors
  o1PassContract o1DretDesugarContract o1ContractFmpLowering unitMemInv
  o1ContractCfgNorm
  venomPassSchedule venomCompilerTypes o1ContractLowerDloadStage
  o1ContractSimplifyCfg o1ContractSue
  o1ContractMakeSsa o1ContractConcretize

(* ===== The pre-walk runs ===== *)

(* SimplifyCFG's pre-walk takes the lowering's output (no PHI, definite
   assignment) to the walk's input (row 0). *)
Theorem o1_contract_simplify_cfg_pre_walk =
  o1ContractSimplifyCfgTheory.o1_contract_simplify_cfg_pre_walk

(* DretDesugar's run keeps every invariant I: it is the identity on
   DRET-free stage contexts. *)
Theorem o1_contract_dret_desugar_pre_walk =
  o1DretDesugarContractTheory.o1_contract_dret_desugar_pre_walk

(* ===== The walk runs, by stage ===== *)

Theorem o1_contract_make_ssa_1 =
  o1ContractMakeSsaTheory.o1_contract_make_ssa_1

Theorem o1_contract_lower_dload =
  o1ContractLowerDloadStageTheory.o1_contract_lower_dload

Theorem o1_contract_make_ssa_2 =
  o1ContractMakeSsaTheory.o1_contract_make_ssa_2

Theorem o1_contract_simplify_cfg =
  o1ContractSimplifyCfgTheory.o1_contract_simplify_cfg

Theorem o1_contract_sue =
  o1ContractSueTheory.o1_contract_sue

Theorem o1_contract_cfg_normalization =
  o1ContractCfgNormTheory.o1_contract_cfg_normalization
