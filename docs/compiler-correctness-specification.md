# Compiler correctness specification

This document records the intended boundary and theorem family for the compiler correctness proof. It is a planning specification, not yet a claim that the corresponding theorems are proved.

## Authoritative compiler revision

The Python compiler revision is always the revision in [`../VYPER_PIN`](../VYPER_PIN). Compiler definitions, fixtures, language-test exports, and downstream generated inputs must use the same pin.

## Intended compiler boundary

The first correctness theorem begins after parsing and frontend elaboration. Its input is expected to consist of:

- a HOL representation of an elaborated Vyper module/AST;
- type and source/module information required by lowering;
- compiler metadata not formally recomputed from the AST;
- compiler settings, EVM version, and metadata policy;
- validity hypotheses connecting these inputs.

The parity audit must classify each metadata item as formally computed, related to external frontend output, or trusted. These assumptions should be packaged in a stable compiler-input validity predicate.

### Initially outside the theorem

Unless later brought into scope, the following are not verified by the first compiler theorem:

- parsing raw Vyper source;
- correctness of the Python JSON/AST exporter;
- complete Python semantic analysis and type checking;
- correctness of supplied metadata absent an explicit HOL relation.

These exclusions must remain visible in theorem statements or in a clearly referenced boundary predicate.

### Executions outside the current theorems

The call and deployment theorems apply to frames that satisfy their entry
relations.

- **Calls may execute code installed at another address.** In
  `vyper_call_correct_deployed` and `vyper_call_correct_deployed_mods`,
  the provider address holds the compiled runtime followed by the immutable
  section for the execution address. `call_entry_rel` equates the frame code
  with the provider's code and requires nonempty code at the execution address.
  Storage, source typing and immutables are indexed by the execution address.
  This covers frames entered by a call to an EIP-7702 delegated account, by
  CALLCODE, or by DELEGATECALL with any inherited value, when the other entry
  premises hold. `frame_tx_rel` matches `msg.value`. When `is_delegate` is set,
  the source checks payability for that value and `world_rel` relates the
  accounts without an entry transfer. `self.codesize` uses the executing code
  including its immutable section. Account code reads still use the addressed
  account.
- **Root transactions.** The ordinary transaction-level
  theorems require the code installed at the target to be the executing code.
  Root transactions to EIP-7702 delegated accounts are outside their scope.
- **Deployment covers fresh root and nested creation frames.** The deployment
  correctness and gas-sufficiency headlines cover transaction creation and
  frames started by another contract's `CREATE` or `CREATE2`. The creation
  frame is the head of `es.contexts` and its output is directed to the new
  account. The target starts with empty persistent and transient storage.
  The factory's own transient storage may be nonempty. Transaction-level
  composition of a factory deployment with a subsequent call is outside
  these frame theorems.
- **No whitelist premise.** None of the four top theorems assumes
  `supported_program` or `supported_program_deploy`. Each derives them from
  the checker acceptance in `source_typing_ok` or `deploy_typing_ok` and the
  layouts that `call_state_rel` or `deploy_state_rel` fix, through
  `check_contract_supported_program` and
  `check_contract_supported_program_deploy`
  (`lowering/whitelist/whitelistCheckerGateScript.sml`).
- **Initcode is the deploy bytecode followed by the canonical constructor
  arguments.** `deploy_state_rel` requires
  `ctxt.msgParams.code = deploy_bc ++ args_bytes` and
  `constructor_args_encode tops tx args_bytes`. Initcode with trailing bytes, or
  with a non-canonical encoding of the constructor arguments, is outside the
  theorem; the source `load_contract` takes typed argument values, not raw
  initcode.

One conjunct reads like a limit but is not one: a deployment target that already
holds ether is covered. `deploy_state_rel` requires
`account_empty (lookup_account tx.target es.originalAccounts)`, which constrains
only the original-accounts snapshot. Verifereum resets the creation target's
entry in that snapshot to `empty_account_state` when a creation starts (both the
transaction-level creation and `proceed_create`). The live account comes from
`es.rollback.accounts = accounts_after_transfer tx am.accounts`, and nothing
constrains its balance to zero.

What the theorems compare on the executions they do cover is in
[Observational correctness](#observational-correctness) and
[Observations, resources and limits](#observations-resources-and-limits).

## Compiler stages

The first end-to-end result should compose:

1. Vyper-to-Venom lowering;
2. a named minimal mandatory Venom pipeline;
3. Venom-to-assembly generation;
4. assembly and symbol resolution to bytecode;
5. bytecode execution correspondence.

Optional O2/O3/Os pipelines are later interchangeable refinements, not prerequisites for the first theorem.

## Required functional scope

Subject to language features represented by the formal AST and pinned lowering definition, the intended scope includes:

- runtime and deployment compilation;
- internal function calls and returns;
- external calls and static calls;
- contract creation supported by lowering;
- nested EVM contexts;
- fallback and selector dispatch;
- ABI arguments and return data (for revert data, see [Revert data](#revert-data));
- persistent and transient storage;
- memory and immutables;
- logs and externally visible account effects;
- success, return, halt, revert, and applicable error behavior.

Unsupported pinned-compiler features must be listed explicitly rather than hidden in failed compilation cases or catch-all theorem conclusions.

## Observational correctness

The source and EVM executions need not have identical internal states. Correctness should relate externally meaningful observations, expected to include:

- execution outcome;
- ABI-encoded return data, and on failure that the frame failed (revert data is
  compared for a source `Error (RevertData d)` and for undispatchable calldata; see
  [Revert data](#revert-data));
- persistent account state and balances;
- transient storage where visible within the transaction model;
- logs;
- created contracts and deployed runtime code;
- externally visible effects of calls.

Internal Venom variables, compiler temporary memory, spills, labels, stack layout, and program counters are simulation details rather than source observations.

The exact observation type/relation is a phase-2 deliverable. It should support composition and nested calls without requiring equality of irrelevant target internals.

### Revert data

Call and deployment use `exception_outcome_rel`
(`lowering/e2eDefsScript.sml`) for frame failures. A source `AssertException s`
requires a `Reverted` frame outcome and `frame_raises es Reverted`, with any
failed frame outcome allowed for `s = "UNREACHABLE"`. A source
`Error (RevertData d)`, such as a bubbled `extcall` failure, also requires a
`Reverted` frame outcome raised by the frame itself, whose output bytes are
exactly `d`. For other source errors, both relations accept any failed frame
outcome. Outside `Error (RevertData d)` the relations quantify existentially
over the output bytes of `frame_outcome`, which leaves assertion reason strings
unspecified. The one further exception is
calldata for which `calldata_dispatch tops tx.calldata = NONE`
(`semantics/vyperCalldataScript.sml`): a selector miss in a contract without
`__default__`, fewer than 4 bytes without `__default__`, or a selector hit whose
calldata is shorter than its static head or whose arguments fail to decode. There
`calldata_result_rel` requires `frame_raises es Reverted` and a `Reverted` frame
outcome with empty return data, unless the frame is resource-starved
(`frame_resource_starved`), the other disjunct of the conclusion. Deployment
failures carry these obligations only where its result relation applies:
`e2e_deploy_correctness` concludes `creation_resource_starved es r es' \/
deploy_call_result_rel ...`, and `deploy_call_result_rel` requires
`deploy_result_rel` only for gas fillings that satisfy `deploy_storage_ok`.

## Calls and nested contexts

### Fixed storage regions

The single-module headline `vyper_call_correct_deployed` takes the installed
contract as `deployed H`, which includes initial storage validity on `H`
for well-typed transactions to the execution address. It gives back `deployed H`
in `world_after_call` if the execution address and code provider are both
absent from the deletion queue and `frame_entered_at am es` holds. For a nested
frame, `frame_entered_at` requires
the caller's saved snapshot to hold the entry world's accounts and transient
storage. It holds for a root frame without a snapshot condition.
For a nested frame, that world uses the live accounts, transient storage
and deletion queue after the frame settles. The resumed caller holds the
logs from a successful frame. The next frame starts with empty logs.
A successful root call gives the next transaction's world, and a failed
root call gives the entry world. `e2e_deploy_correctness_deployed`
establishes the same deployment predicate in `world_after_call` on
successful creation at a surviving target. The target serves as both the
execution address and the code provider.

The underlying theorem `vyper_call_correct` quantifies over a fixed
set of storage regions and lock slots `H`. Its storage premises are
`storage_ok H am tx`, which requires the initial source state to decode on
those regions, and `call_within H tops am tx es`, which checks the dispatched
source storage trace for every gas filling. The trace check includes the
storage backends the source adopts from external call outcomes.

```sml
  !fin policy tops deploy_bc runtime_bc am tx es H.
    fin IN accepted_finalizers /\
    compile_vyper fin policy tops = SOME (deploy_bc, runtime_bc) /\
    source_typing_ok tops am tx /\
    call_state_rel tops runtime_bc am tx es /\
    LENGTH (call_trace es) < 2 ** 64 /\
    storage_ok H am tx /\
    call_within H tops am tx es
    ==>
    ?r es'.
      run_call es = SOME (r, es') /\
      (frame_resource_starved es r es' \/
       calldata_result_rel H tops am tx es r es')
```

Outside the resource-starvation case, unmatched calldata raises an empty
revert. For dispatched calldata, `call_result_rel H` requires result
agreement at the run's own storage horizon and `storage_ok H am' tx` for the
source machine returned by the call, for each filling covered by
`gas_readings_rel`. The guarded theorem `vyper_call_correct_guarded` supplies
the underlying per-filling result.

### Milestone 1 runtime contract (2026-10-09)

The following subsections document the Milestone 1 boundary at `e4cb0914`.
At that revision, `e2eCorrectness.vyper_call_correct` composed **ADMITTED S1–S7**;
clean generic composition and structural producers do not prove those stages.
See the [dated audit](compiler-proof-status-2026-10-09.md#public-runtime-theorem)
and [dependency inventory](compiler-proof-dependencies.md) for actual owners,
partial/absent producers and built evidence. [TASK060 final validation](compiler-proof-milestone-1-exit-2026-10-09.md)
is complete, without proving the admitted stages.

The current statement is under [Fixed storage regions](#fixed-storage-regions);
its unmatched-calldata arm is described under [Revert data](#revert-data).

The entire public theorem was then:

```sml
!policy tops deploy_bc runtime_bc am tx ret es.
  compile_vyper (K SOME) policy tops = SOME (deploy_bc, runtime_bc) /\
  supported_program tops /\
  source_typing_ok tops am tx /\
  source_storage_ok tops am tx /\
  call_state_rel tops runtime_bc am tx es /\
  valid_vyper_call tops tx (buffer_to_list (FST (HD es.contexts)).msgParams.data) ret /\
  call_outcomes_ok am tx (MAP SND (call_trace es))
  ==>
  ?r es'. run_call es = SOME (r, es') /\
    (frame_resource_starved es r es' \/
     call_result_rel tops ret am tx es r es')
```

This is the actual O1 compiler with identity finalizer `K SOME`, not an
arbitrary minimal/custom pipeline. Exactly seven public premises remain;
L1 produces raw/O1/assembly/plan witnesses and exact runtime bytes from compile
success, and L6–L8 construct initial relations from the supplied boundary.
The whitelist `supported_program` is computational syntax on `tops` alone,
with 101 fixture membership proofs; it is not typing or semantic correctness.

### One fresh frame, including nested callers

A call frame is the head EVM context. `run_call` is Verifereum's execution until
that frame ends; parent frames below it are arbitrary. It is not a claim about
running the entire transaction. `call_state_rel` requires a fresh frame, static or
not (`ctxt.msgParams.static = tx.is_static`): wf_state/Collect mode, memory output, code `runtime_bc ++ section` with
`immutables_section_rel tops (account_immutables am tx.target) section`, its
`parse_code 0 FEMPTY` map, size <=24576, jumpDest NONE, PC0 and empty stack,
memory, logs and return data. Message caller/callee/value and transaction/block
fields agree with the source. Block number is nonzero and <2**255 and the hash
window obeys MIN256 <= length <=256. Entry satisfies `value_transfer_ok`.
The live `es.rollback.accounts` are `accounts_after_transfer` of the source
accounts. This operation moves no value for a delegate frame. Transient
storage agrees, source input logs and pending deletions are empty, and
`es.rollback.toDelete` equals the pending deletions.

The exact singleton main source must already be installed at `tx.target`, with
no exports and declared layout slots. Runtime typing readiness likewise requires
installed sources and ready immutables; it is not readiness for an uninstalled
source target. The live account at `tx.target` must have nonempty code. For
the deployed call headlines, `call_entry_rel` equates the executing frame's
code with the live code at its provider address, which may be `tx.target`.
In the 2026-10-09 statement, `valid_vyper_call` selected
the exact External declaration, nonreentrant flag F, no defaults, no
`__default__`, exact argument count, successful bounded binding and encoded
calldata for the declared argument types, and `ret` was the looked-up return type;
the current theorem has no such premise and cases on `calldata_dispatch` instead.

`frame_outcome` describes both single-frame and nested completion. In the nested
case `handle_exception` pops the selected frame and advances the caller's PC.
For `Memory r`, it pushes the success flag, sets returndata and copies up to
`r.size` bytes to the caller's output memory. For `Code a`, `handle_create`
first attempts code deposit. On success `handle_exception` pushes the created
address `a` and clears the caller's returndata. On failure it pushes zero and
sets the caller's returndata to the failure payload. Successful settlement
appends the frame's logs to the caller. Failed settlement restores the saved
rollback state and discards the frame's logs.
This defined boundary and the selected witnesses are not a proof of environmental satisfiability.

### Outcome oracle and source gas observations

`call_trace es` is the ordered request/outcome trace of **our frame**, not the
trace of every descendant instruction. Requests contain target/value/calldata,
static flag and live pre-call account/transient snapshots; outcomes contain
success, return bytes, post-call accounts/transient storage and logs. Source
`call_external (SOME (MAP SND (call_trace es))) gobs am tx`, Venom and assembly take
these outcomes instead of executing callees. Successful nonstatic outcomes
adopt accounts (including storage/code), transient storage and logs; static and
failed outcomes do not adopt payloads. The source's NONE mode still executes
concrete calls. Arbitrary source SOME lists use this **same evaluator**, not a second
source semantics.

Computed value-zero precompiles 1/2/6/7 take their success from the next
outcome (the EVM can fail them for lack of gas) and, on success, their return
data from pure input. They record a request like any other call, so
`call_requests es = MAP FST (call_trace es)`: when the run succeeds or halts,
the k-th source request agrees with the k-th trace entry's under `request_agree`
(the builtin's request has no gas, so
the STATICCALL's forwarded gas is unconstrained). The source's sha256/ecrecover/ecadd/ecmul builtins take
that outcome too, through a static value-zero request to 2/1/6/7 carrying the
input bytes the lowering passes (`precompile_input`). One path still differs:
an ecadd/ecmul argument that is not a valid curve point makes the source raise
before any request, while the compiled STATICCALL records one before its
ASSERT aborts; `call_result_rel` compares effects only on success or halt, so
this mismatch is outside what the theorem relates. Constructors take outcomes
from their creation frame's trace through
`load_contract (SOME (MAP SND (call_trace es))) ...` in `deploy_call_result_rel`.
Other calls, including nonzero-value precompile calls, remain ordinary oracle calls.
Verifereum still executes callees and any reentrant calls; the oracle abstracts
that whole execution into an outcome. Re-applying a frame theorem to an inner
call requires its own premises. No current theorem connects all source-executed
callees to the EVM outcomes or proves a closed-world/reentrant composition.

`call_outcomes_ok` requires return-data length `< 2**256` and
`accounts_runtime_well_typed` for every outcome, including failed and static
ones. `call_state_rel_call_outcomes_ok` and `deploy_state_rel_call_outcomes_ok`
derive the guard for `MAP SND (call_trace es)` from the call and deploy state
relations, respectively. The finite trace guards `call_storage_ok` for runtime
calls and `deploy_storage_ok` for constructors check the storage regions and
backends observed by the source execution for the chosen gas readings.

The shared entry Venom state has **cc_gas=0**, concrete assembly labels and plan
FMP fields. Venom GAS consumes the frame-local `gas_readings es`, returning zero
when exhausted; assembly also uses frame-local EVM gas readings. There is **no caller-read
gas-reading correspondence** and no source `msg.gas` guarantee. For `gas=`, the
theorem relates only the operand: where requests are compared (success or halt),
`request_agree` requires `r1.cr_gas = SOME g ==> r2.cr_gas = SOME g` of every
compared request. Among the call forms the theorem covers (`extcall`,
`staticcall`, `send` and `raw_call`, delegate form included), a call with an
explicit source `gas=` value therefore forwards exactly that gas operand on its
CALL, STATICCALL or DELEGATECALL, and a `send` without `gas=` records 0, so its
operand must be 0. The operand of any other call without `gas=` is unconstrained,
creations and the precompile builtins record none, and the gas the callee
actually receives is not related.
The result relation ties source gas observations to the frame's EVM gas readings only through `gas_readings_rel (gas_readings es)`: it fixes some slots of the source's gas observations so that the fixed (`SOME`) slots together with the unused readings are a permutation of `gas_readings es`, and the result must hold for every value in an unfixed (`NONE`) slot and every appended tail, which the EVM readings do not constrain. The old
2026-09-29 gas-oracle account of this design is superseded by the outcome oracle.

### Observations, resources and limits

- Success requires a successful frame outcome, `tx_return_bytes` (raw return
  bytes for raw-return functions, otherwise `return_bytes`), account agreement
  after EVM pending deletions and transient-storage agreement modulo dead target
  storage, ordered concrete logs and
  `LIST_REL (request_agree H tx.target) rqs (call_requests es)`, where `H` is the
  run's own storage horizon in `call_result_rel_at`, not the theorem's fixed
  `H`. A source halt (`HaltException`) requires a successful
  frame outcome with empty output, the source's ordered logs and the same account,
  transient-storage and request agreement (`effects_agree`). Requests and these effects are compared
  only on success or halt; `exception_outcome_rel` compares none of them on
  failure. Terminal leftover outcome lists are not related observations.
- Assertion/raise requires Reverted, except `"UNREACHABLE"` permits any failure.
  A source `Error (RevertData d)` requires `Reverted` with output bytes exactly
  `d` in both the call and deploy theorems. Other non-exempt source errors
  require a failed frame of any kind, and their failure payload is unspecified
  (see [Revert data](#revert-data)). Lowering requires a
  terminating Halt/Abort, never a stuck Error, OK, IntRet or fuel-zero escape;
  escaped Break/Continue/Return control has no corresponding result clause.
  The pipeline is a forward simulation with deliberately weaker failure
  observations.
- The sole source exemption is exact `RuntimeError "transfer_value recipient overflow"`.
  The call and deployment state corollaries rule this error out under their
  well-formed state hypotheses, so the headline relations retain their full
  failure obligations. `"abi_decode invalid"`, `"abi_decode conversion"` and
  static-only decoder failures are not exempt.
- The shared `frame_starved` alternative requires the frame to raise
  `OutOfGas` or `StackOverflow`. In the published call and deploy correctness theorems, StackOverflow
  requires that no fuel makes `bytecode_stack_check` pass at `stack_limit`
  on the entry frame's actual code. This uses installed code including
  immutables for a call and initcode including constructor arguments for
  deployment. A
  value-zero computed precompile that the EVM fails for lack of gas is not an
  alternative: its failure is the call's oracle outcome, which the source and
  Venom both take. The call theorem gives no gas bound or guarantee of
  success regardless of resources; the companion `vyper_call_gas_sufficient_deployed`
  guarantees a run with enough added gas. On unmatched calldata the entry
  frame cannot raise OutOfGas. When `calldata_dispatch` selects a source call, the same
  holds for a fixed horizon with `deployed H` at entry and `call_within H`
  on the raised-gas run, with no exempt source observation
  (`~gas_source_exempt`) and fewer than 2⁶⁴ entries. The identity
  case composes proved lowering, O1 fuel/memory and codegen gas bounds. The
  assembly-optimizer case is proved from the same stages.
  `call_entry_reachable_create_size_ok` proves the initcode size bound for
  reachable creation instructions by using the selected raw run and
  transporting the bound through O1. `deploy_entry_reachable_create_size_ok`
  proves the corresponding bound for deployment. The deploy companion
  `e2e_deploy_gas_sufficient` composes the deployment stage bounds. With
  enough added gas, and under
  `deploy_entry_rel` and `horizon_ok H` at entry, plus `deploy_within H`, no
  exempt source observation and fewer than 2⁶⁴ trace entries on the raised-gas
  run, `frame_raises` for `OutOfGas` in the creation frame implies that the
  code to deposit exceeds the runtime code-size limit. The gas bounds for both
  finalizers cover `RETURNDATACOPY` and the execution that follows it. These
  bounds use the EVM model's unbounded natural-number gas budget.
- msg.gas beyond `gas_readings_rel`, `gas=` beyond its forwarded operand and
  arbitrary unsupported programs are outside this runtime contract. Static entry
  (`ctxt.msgParams.static = tx.is_static`), runtime immutables (`installed_code_rel`
  over `account_immutables am tx.target`) and a `__default__` reached by
  `calldata_dispatch` are covered. Environmental satisfiability,
  transaction entry/storage and callee-outcome producers remain Milestone 7
  obligations; selected boundary regressions do not discharge them.

`e2e_deploy_correctness_deployed` covers fresh root and nested creation
frames with canonical constructor arguments, deployment typing, an uninstalled
source target and an empty target account in `es.originalAccounts`. It requires
fewer than 2⁶⁴ entries in the creation frame's call trace. Source reads of `self.code`
use the creation frame's code, including in the assembly-optimizer case. With
the finite storage guard, the result relation uses the constructor's call outcomes and
compares accounts and transient storage at the run's storage horizon,
along with logs and call requests. Successful installation returns and deposits
`runtime_bc ++ section` satisfying `immutables_section_rel`.
`venomToAsmProps.gen_fn_simulation` (Milestone 4.2) is proved; S7's
`codegen_correct` uses it through `codegenEntrySim`. The
[completed retirement ledger](../lowering/e2eLegacy.md) retains original proof
history and maps all obsolete APIs to the clean new boundary; no compatibility
bridge is a current producer. Final project/generated/all101/strict bytecode
checks passed in [TASK060](compiler-proof-milestone-1-exit-2026-10-09.md);
historical TASK065 parity retains its original scope, not the final certificate.

## Pipeline configurations

### Initial configuration

Define a dedicated minimal pipeline containing only transformations required to make lowering output acceptable to codegen. Its theorem must provide both semantic preservation and the codegen-readiness invariants consumed downstream.

### Optional configurations

O2, O3, Os, and custom pipelines should later be proved as alternative certified implementations between the same lowering and codegen interfaces.

## Memory safety and codegen readiness

Memory safety is included to the extent required by end-to-end correctness. The proof should first identify exact downstream requirements, such as:

- agreement between lowered ALLOCA instructions and runtime allocations;
- correct allocation-base values in variables;
- bounds for derived pointers;
- separation of compiler spill memory from program allocations;
- validity of ABI and temporary buffers.

Lowering must establish these conditions and mandatory passes must preserve them. A broad standalone `lowering_memory_safe` theorem is optional unless it is the best interface for discharging these obligations.

## Environmental assumptions

The final statements will need explicit assumptions concerning at least:

- valid elaborated compiler input and metadata;
- selected EVM version/fork;
- sufficient fuel or the appropriate terminating execution relation;
- gas modeling differences between source and EVM semantics;
- behavior/specifications of external contracts not compiled in the same closed world;
- cryptographic and host operations inherited from Verifereum;
- absence or treatment of target resource exhaustion.

Phase 2 must distinguish genuine environment assumptions from compiler invariants that earlier stages are responsible for proving.

The limits of the current theorems include root transactions to EIP-7702
delegated accounts, non-canonical initcode and transaction-level factory
deployment followed by a call. See
[Executions outside the current theorems](#executions-outside-the-current-theorems).

## Planned theorem family

Prefer a family of composable results over one monolithic theorem.

### Stage theorems

- lowering correctness;
- minimal-pipeline semantic and invariant preservation;
- Venom-to-assembly simulation;
- assembly-to-EVM simulation;
- codegen correctness.

### End-to-end theorems

- runtime external-call correctness;
- deployment correctness;
- correctness with the minimal mandatory pipeline;
- O2/O3/Os correctness corollaries;
- nested/multi-contract composition where assumptions permit.

## Specification completion criteria

This specification is stable enough for major proof work when:

- every compiler input is classified at the formal boundary;
- source and target observations are defined;
- the minimal pipeline is identified;
- calls/nested-context semantics are selected;
- environmental assumptions are explicit;
- stage theorem statements compose without unproved hidden side conditions;
- known counterexamples no longer apply to the proposed statements.
