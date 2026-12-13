"""O2 pass ownership and the executable coverage of the baseline."""
__all__ = ["D1_ONLY", "NOT_SERVED", "OWNERS", "NOP_CLEANUP_OWNERS"]

OWNERS = {
    "AffineFoldingPass": "plan",
    "AlgebraicOptimizationPass": "D10",
    "Mem2Var": "plan",
    "LoadElimination": "D15/D16",
    "RevertToAssert": "D1",
    "RemoveUnusedVariablesPass": "D1",
    "CSE": "D19",
    "BranchOptimizationPass": "plan",
    "BranchOptimizationHOL": "D4",
    "AssertCombinerPass": "D1",
    "FmpPrunePass": "plan",
    "FunctionInlinerPass": "plan",
    "ConcretizeMemLocPass": "plan",
}

D1_ONLY = {
    "AssignElimination": "D1",
    "PhiEliminationPass": "D1",
}

NOT_SERVED = {
    "SCCP": "D13",
    "MemMergePass": "D2",
    "InternalReturnCopyForwardingPass": "D9/D8",
    "ReadonlyInvokeArgCopyForwardingPass": "D9/D8",
    "DeadStoreElimination": "D17/D18",
    **D1_ONLY,
}

NOP_CLEANUP_OWNERS = {
    "AssignElimination": "AssignElimination follow-up",
    "ConcretizeMemLocPass": "ConcretizeMemLoc, open",
    "CSE": "D19",
    "DeadStoreElimination": "D17",
    "InternalReturnCopyForwardingPass": "D9",
    "LoadElimination": "D15",
    "ReadonlyInvokeArgCopyForwardingPass": "D9",
    "SCCP": "D13",
}
