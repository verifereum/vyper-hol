## Summary

vyper-hol proves, in the HOL4 theorem prover, that Vyper contracts compiled
by its compiler definition behave on the EVM the way the Vyper source says
they should. Four theorems state this for a contract built from a list of
modules (imports and exports); a single-file contract is the case of one
module and no exports:

- **Deployment correctness**
  ([`e2e_deploy_correctness_deployed_mods`](#thm-e2eModsDeployed-e2e_deploy_correctness_deployed_mods)):
  when its hypotheses hold, running the compiled deployment bytecode
  either stops by starvation (below) or gives the constructor's result,
  and then, if the constructor succeeded and the new account isn't
  scheduled for deletion, the contract is deployed, as the call theorems
  assume, in the world the creation frame hands over.
- **Call correctness**
  ([`vyper_call_correct_deployed_mods`](#thm-e2eModsDeployed-vyper_call_correct_deployed_mods)):
  a later call to that contract, with any calldata, either gives the
  result the source semantics gives or stops by starvation (below), when
  the call's own hypotheses hold; and, whether the frame is nested or the
  whole transaction, when neither the contract nor the account holding its code
  is scheduled for deletion and the frame was entered by a call made in the
  world it started from
  (below), the contract is still deployed in the world after the call,
  storage condition included. The code may be held by another account than the
  one it runs for, as with an EIP-7702 delegated account (below).
- **Gas sufficiency for deployment and for calls**
  ([`e2e_deploy_gas_sufficient_mods`](#thm-e2eModsDeployed-e2e_deploy_gas_sufficient_mods),
  [`vyper_call_gas_sufficient_deployed_mods`](#thm-e2eModsDeployed-vyper_call_gas_sufficient_deployed_mods)):
  starvation (below) by running out of gas is avoidable: with enough gas,
  the compiled code doesn't run out of gas, provided the larger-gas run
  meets the storage and call-trace conditions and the source doesn't stop
  with one of a few listed errors; a deployment may still run out when its
  runtime code exceeds the EVM's code-size limit. Starvation by stack
  overflow is ruled out when the code passes the static stack check.

For a single-file contract (a one-element module list `[(NONE, tops)]` with
no exports), the theorems `e2e_deploy_correctness_deployed_mods_singleton`,
`vyper_call_correct_deployed_mods_singleton`,
`e2e_deploy_gas_sufficient_mods_singleton` and
`vyper_call_gas_sufficient_deployed_mods_singleton` prove each statement
equal to its single-module counterpart (`e2e_deploy_correctness_deployed`,
`vyper_call_correct_deployed`, `e2e_deploy_gas_sufficient` and
`vyper_call_gas_sufficient_deployed`), and `deployed_mods_singleton` proves
`deployed_mods` equal to `deployed`.

All four are proved with no admitted steps at the commit this page was
built from: `holbuild check` reports each one clean. Each theorem is
stated in full below the words that explain it, with every hypothesis and,
at the end of the page, the definitions they rest on. The explanations
simplify: where they and the statements differ, the statements are what
is proved.

## What is being related

A **source semantics** and an **EVM semantics**, both written in HOL4 as
executable functions:

- The Vyper semantics is vyper-hol's definitional interpreter. A contract is
  a list of modules `mods`, each a list of top-level declarations, which
  vyper-hol's own frontend translates from the annotated AST that Vyper's
  parser and type checker produce, and an export list `exps`, which says
  which functions of imported modules the contract exposes. The frontend
  evaluates compile-time constants itself, from their source expressions.
  `load_contract`
  runs the constructor and `call_external` runs one external call. The
  interpreter is tested against Vyper's own test suite.
- The EVM semantics is [Verifereum](https://github.com/verifereum/verifereum)'s
  (`run_call` runs one call frame to completion, nested calls included),
  tested against the Ethereum execution spec tests.

The compiler is the HOL function
[`compile_vyper_mods fin policy mods exps`](#nx-compileUnit-compile_vyper_mods),
which returns the deployment bytecode and the runtime bytecode, or nothing
if it refuses the contract. It lowers Vyper to Venom, Vyper's intermediate
representation, runs the Venom passes of Vyper's `-O1` pipeline, and
generates EVM assembly and bytecode. `fin` is the last step on the assembly:
either nothing, or the assembly optimizer
([`accepted_finalizers`](#def-asmOptimizer-accepted_finalizers)).
`policy` is any compiler setting. The definition follows the Vyper compiler
at the commit in the repository's `VYPER_PIN`, and the two are compared
byte for byte on test contracts; the theorems are about this definition,
not about the Python program.

External calls are where the contract meets code it doesn't control. The
source semantics does not run other contracts: it reads what each external
call (or contract creation) returned from the EVM run's own **call trace**,
`call_trace es`. When the run succeeds, the theorems then say the
compiled code made the same calls as the source, in the same order and
with the same targets, values and data; when it fails, they constrain
only how the frame fails.

Gas is the other value the source can't compute: `msg.gas` depends on the
compiled code. The source takes each `msg.gas` from a list of **gas
readings**
([`gas_readings_rel`](#def-e2eDefs-gas_readings_rel)): the
theorems match some of the source's readings to values the EVM's `GAS`
instructions returned, not necessarily in the same order, and the result
holds for every list of readings consistent with that matching, the
unmatched ones taking any value. Gas forwarded to a call is not a
reading: when the source call gives a `gas=` amount, the compiled call
passes that amount as the call instruction's gas operand (the EVM may
give the callee less, under its own cap on forwarded gas); otherwise the
operand is not constrained.

## What the hypotheses ask of the caller

Each theorem's hypotheses are listed below its statement, with a
plain-language note on each. In groups:

- **The compiler accepted the contract.** `compile_vyper_mods` returned bytecode,
  with one of the accepted finalizers.
- **The contract type-checks.** vyper-hol's own contract checker
  (`check_contract`) accepts its modules, the export list is valid for
  them, and the source state and transaction are
  well typed: values fit their types and machine words. This is a check the
  theorem's user runs on their contract, by evaluation in HOL.
- **The EVM starts where the source starts.** A fresh frame (for deployment,
  a fresh creation frame) whose caller, callee, value, calldata and block
  fields match the source transaction, after any value transfer on entry,
  and an EVM state with in-range balances and buffers. For a call, the frame
  runs the code held at an address `p`, the target itself or another
  account, and the target's account has code.
- **Bounded call trace.** Fewer than 2⁶⁴ external calls are observed.
- **A fixed set of storage regions, `H`.** Vyper places `HashMap` entries at
  keccak-derived slots. Rather than assume keccak never collides, the
  theorems take a finite list of storage regions and nonreentrancy lock
  slots. They require each region to fit in the slot space, distinct
  regions of the same kind not to overlap, transient regions to avoid the
  lock slots, for a call, the source's initial storage to decode on the
  regions ([`storage_ok`](#def-e2eCorrectness-storage_ok), part of
  `deployed_mods`; deployment doesn't assume it and, under the conditions
  below, establishes it in the world the creation frame hands over), and the
  source run, for every gas filling, to keep within them: every storage
  region it uses is in `H`, every lock it takes is in the lock list, and
  every storage it takes back from a called contract decodes on the
  regions ([`call_within_mods`](#def-e2eModsDefs-call_within_mods),
  [`deploy_within_mods`](#def-e2eDeployModsDefs-deploy_within_mods)).
  The contract's storage and transient storage then agree with the
  source's at every byte except the unused bytes of a value's layout in a
  region the run touched; other accounts agree exactly.

## Deployment correctness

When the hypotheses below hold, the EVM runs the deployment bytecode
followed by the ABI-encoded constructor arguments in a fresh creation
frame. The frame can start a transaction or be entered by another
contract's `CREATE` or `CREATE2`. The target's persistent and transient
storage start empty. The run finishes, and either the frame is
**starved** (below), or:

- the result matches the source constructor's
  ([`deploy_result_rel_at_mods`](#def-e2eModsDeployed-deploy_result_rel_at_mods)):
  on success the account holds the runtime bytecode followed by the
  encoded immutables (or, if the constructor self-destructs, no code and
  the account is scheduled for deletion), and balances, storage,
  transient storage, logs and the calls the constructor made all agree
  with the source's; when the
  source constructor fails, the frame fails as described for calls below; and
- on success, unless the new account is scheduled for deletion, the
  contract is [`deployed_mods`](#def-e2eModsDeployed-deployed_mods) at its address:
  its code is installed there, and for every well-typed transaction to it the
  source state is well typed and deployed, and its storage meets the
  storage condition for `H`.

Of the call theorems' hypotheses, `deployed_mods H` is the one about the
installed contract and its state that deployment can supply. Unless the frame starved, after a successful
deployment whose account isn't scheduled for deletion, the deployment theorem
gives it in the world the
creation frame hands over,
[`world_after_call`](#def-e2eDeployed-world_after_call). After a root
creation that is the next transaction's world,
[`next_source_machine`](#def-e2eDefs-next_source_machine), which applies
deletions and clears transient storage, logs and pending deletions. After a
successful nested creation it is the world the factory resumes in, with the
EVM's live accounts, transient storage and pending deletions. The resumed
factory already holds the creation frame's logs, so the source world's
frame-local logs are empty. A call whose own hypotheses (below) hold,
`deployed_mods H` included, is covered by the call theorems. When neither the
contract nor the account holding its code is scheduled for deletion and the
frame was entered by a call made in the world it started from, call
correctness hands the same `deployed_mods H` on to the world after that call.
The factory's own code that runs between a nested creation and a later call
in the same transaction is not covered (below).

<!-- dossier: thm-e2eModsDeployed-e2e_deploy_correctness_deployed_mods -->

## Call correctness

For a deployed contract and any transaction to it, with any calldata,
when the hypotheses below hold, the EVM run of the call frame finishes,
and either the frame is starved, or
([`calldata_result_rel_mods`](#def-e2eModsDefs-calldata_result_rel_mods)):

- if the calldata is dispatched to no function (dispatch runs over the
  main module's external functions and the exported ones;
  [`calldata_dispatch_mods`](#def-e2eModsDefs-calldata_dispatch_mods)
  returns nothing), the frame reverts with empty return data;
- otherwise the result matches the source semantics' run of the function it
  is dispatched to
  ([`call_result_rel_at_mods`](#def-e2eModsDefs-call_result_rel_at_mods)):
  - a normal return gives the ABI encoding of the returned value as return
    data (for a `@raw_return` function, the returned bytes themselves),
    with the same balances, storage, transient storage, logs and
    outgoing calls;
  - `selfdestruct` halts with the same effects;
  - a failed `assert` or a `raise` reverts (with `UNREACHABLE` the frame may
    fail in any way); when the source reverts with data (a custom error,
    `raw_revert`, or a revert passed on from a called or created contract),
    the frame's revert data is exactly that data; any other runtime error of
    the source (an overflow, an index out of bounds) makes the frame fail.

The contract's state lives at the transaction's target; its code is held
at an address `p`
([`deployed_mods`](#def-e2eModsDeployed-deployed_mods),
[`call_entry_rel`](#def-e2eDeployed-call_entry_rel)). After a deployment
`p` is the target. The two differ when the EVM runs one account's code
for another: a call to an EIP-7702 delegated account, a `CALLCODE`, or a
`DELEGATECALL`. A `DELEGATECALL` frame inherits `msg.value` without a value
transfer on entry. The entry still checks payability. The account at `p` holds
the runtime bytecode followed by the encoding of the target's immutables, the
target's account has code of its own, and storage, balances and the
source state are the target's. Where the deployment theorem gives
`deployed_mods`, it is with `p` the new account; for another `p` it is the
theorem user's to establish. `self.codesize` is the length of the running
code, immutables included.

Whether or not the frame starved, when neither the contract nor `p` is
scheduled for
deletion afterwards and the frame was entered by a call made in the world
it started from (the snapshot condition below), it is still `deployed_mods H`,
storage condition included,
in the source world after the call
([`world_after_call`](#def-e2eDeployed-world_after_call)), for a nested
frame as for a root one. A later call whose own hypotheses hold,
`deployed_mods H` included, is covered again; after a nested frame the
caller's own code runs in between (below).

- `run_call` returns `INL ()` when the frame was nested and control went
  back to its caller, `INR NONE` when a root frame succeeded,
  `INR (SOME exc)` when a root frame failed. `world_after_call` is the
  source world in each case: for a nested frame, the starting world with
  the EVM's current accounts, transient storage and deletion queue, with
  empty frame-local logs. A successful root frame gives the next
  transaction's world. A failed root frame gives the starting world.
- The nested case needs the caller's saved snapshot (the state the EVM
  restores if the frame fails) to hold the accounts and transient storage
  of the world the call started from, before any value transfer on entry.
  The EVM's call instructions save exactly that state, taken just before
  the value transfer; these theorems take the condition as a hypothesis
  and do not prove it. At a root frame the condition is vacuous.
- A nested frame that fails restores that snapshot, so the world's
  accounts and transient storage are those it started from, and the
  contract is still deployed. The frame's result does not say whether a
  nested frame succeeded, and the definition does not need to know.
- Not covered: between two calls in one transaction the caller's own code
  runs. Code that runs as another account cannot change this contract's
  code or storage except by calling it (verifereum proves this in rely
  form). A caller that runs as the contract's own account, as a
  `DELEGATECALL` or `CALLCODE` caller or a delegated account's code does,
  can write that storage directly. Either way, composing the caller's
  code with this theorem is not stated here.

<!-- dossier: thm-e2eModsDeployed-vyper_call_correct_deployed_mods -->

## Gas sufficiency

Each correctness theorem allows the run to stop by **starvation**
([`frame_starved`](#def-e2eDeployed-frame_starved)): the frame
ran out of gas, or overflowed the EVM stack in code that fails a static
stack-height check (`bytecode_stack_check`); so when the code passes that
check, starvation can only be running out of gas. The gas theorems say
that, under conditions, starvation by running out of gas is avoidable:
there is an amount of gas `g` such that, with `g` or more added to the
frame, it does not run out of gas.

- For a call whose calldata is dispatched to no function, this needs no
  condition on the larger-gas run.
  Otherwise it holds when, given the calls' outcomes in the larger-gas
  run, the source run of that function stays inside the storage
  regions `H` (below) for every gas filling, the larger-gas run's call
  trace is bounded, and, for every gas filling, that source run does not
  stop with one of the errors listed in
  [`gas_source_exempt_mods`](#def-e2eModsDefs-gas_source_exempt_mods):
  a value transfer that would overflow the recipient's balance
  ([`unspecified_behaviour_exempt_mods`](#def-sourceExemptMods-unspecified_behaviour_exempt_mods)),
  a contract creation whose init code exceeds the EVM's size limit (no
  amount of gas helps there), or, in a static call, `UNREACHABLE` or a
  runtime error other than a missing gas reading.
- For deployment, under the same three conditions on the larger-gas
  constructor run (with `deploy_gas_source_exempt_mods` in place of
  `gas_source_exempt_mods`), `OutOfGas` in the creation frame implies
  the runtime bytecode plus immutables exceeds the EVM's code-size limit.
  This applies to root and nested creation frames.

<!-- dossier: thm-e2eModsDeployed-e2e_deploy_gas_sufficient_mods -->

<!-- dossier: thm-e2eModsDeployed-vyper_call_gas_sufficient_deployed_mods -->

## What the theorems do not cover

- **Contracts the compiler definition refuses.** If
  `compile_vyper_mods` returns nothing, the theorems say nothing.
- **The frontend and the Python compiler.** Vyper's parsing and semantic
  analysis are not verified, and neither is vyper-hol's translation of
  their annotated AST into `mods` and `exps`: the theorems
  take it as given, whatever produced it, and ask only that
  `check_contract` accept it and the compiler compile it (with the other
  hypotheses). They are about
  the HOL compiler definition, not the `vyper` executable.
- **Reason strings and exact gas.** The revert data of an `assert` or a
  `raise` without a custom error, such as a reason string, isn't compared.
  Gas sufficiency says some amount of gas is enough; it gives no bound.
- **Whole transactions.** The four theorems are about one frame. Between a
  nested creation and a later call in the same transaction the factory's
  own code runs, and composing it with these theorems is not stated here.
  The repository's whole-transaction theorems, which this page doesn't
  show, exclude root transactions to EIP-7702 delegated accounts.

## Checking it yourself

All the proof scripts are public. From a checkout of
[vyper-hol](https://github.com/verifereum/vyper-hol) at the commit in the
page's header, with [holbuild](https://github.com/HOL-Theorem-Prover/holbuild):

```sh
holbuild check e2eModsDeployedTheory:e2e_deploy_correctness_deployed_mods \
  e2eModsDeployedTheory:vyper_call_correct_deployed_mods \
  e2eModsDeployedTheory:e2e_deploy_gas_sufficient_mods \
  e2eModsDeployedTheory:vyper_call_gas_sufficient_deployed_mods
```

This builds every theory the theorems depend on and reports each theorem
clean when it rests on no admitted step, oracle or extra axiom.

<!-- dossier: index -->
