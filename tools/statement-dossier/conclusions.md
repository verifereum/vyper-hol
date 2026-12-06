# e2e_deploy_correctness_deployed_mods

## run_call

The EVM run of the creation frame finishes, with result `r` and final
state `es'`.

## frame_starved

Either the frame starved: it stopped with `OutOfGas`, or with
`StackOverflow` in code that fails the static stack check.

## gas_readings_rel

Or the rest holds for every list of gas readings `gs` consistent with the
values the EVM's `GAS` instructions returned in this run.

## deploy_result_rel_at_mods

The run's result matches the source constructor's, run on the modules and
their export list with those readings and with the call outcomes this run
observed.

## IN

What follows applies when the new account is not scheduled for deletion.

## load_contract

The source constructor succeeds, giving the source machine `am'`.

## deployed_mods

The contract is deployed at its address in `world_after_call am' r es'`.
This gives the `deployed_mods H` condition used by the call theorems,
including storage validity for `H`. After a nested creation that is the
world the factory resumes in. After a root creation it is the next
transaction's source world.

# vyper_call_correct_deployed_mods

## run_call

The EVM run of the call frame finishes, with result `r` and final state
`es'`.

## frame_starved

Either the frame starved: it stopped with `OutOfGas`, or with
`StackOverflow` in code that fails the static stack check.

## calldata_result_rel_mods

Or the run gives the source's result: if the calldata is dispatched to no
function of the deployed interface, the frame reverts with empty return data;
otherwise the result matches the source run of that function on the decoded
arguments.

## IN

Whatever the result, when neither the contract nor the address `p` holding
its code is scheduled for deletion after the run,

## frame_entered_at

and the frame was entered by a call made in world `am`: the caller's saved
snapshot (what the EVM restores if this frame fails) holds `am`'s accounts
and transient storage, from before any value transfer on entry. A root frame
has no caller, so nothing is asked of it.

## deployed_mods

then the same `deployed_mods H`, with the same `p`, storage condition
included, holds in the
source world after the call (`world_after_call`), whether the frame was
nested or the whole transaction.

# e2e_deploy_gas_sufficient_mods

## g

There is an amount of gas `g` such that the rest holds for every `g'` of
at least `g` added to the creation frame's gas.

## run_call

The run with the added gas finishes, with result `r` and final state `es'`.

## deploy_within_mods

If the source constructor, run with that run's call outcomes, stays within
`H` for every gas filling,

## deploy_gas_source_exempt_mods

does not stop with one of the listed errors for any gas filling,

## LENGTH

and the run's call trace has fewer than 2⁶⁴ entries,

## frame_raises

then if the creation frame still raises `OutOfGas`,

## max_code_size

the runtime bytecode with the immutables appended is longer than the EVM's
code-size limit.

# vyper_call_gas_sufficient_deployed_mods

## g

There is an amount of gas `g` such that the rest holds for every `g'` of
at least `g` added to the call frame's gas.

## run_call

The run with the added gas finishes, with result `r` and final state `es'`.

## call_within_mods

If the source run, with that run's call outcomes, stays within `H` for
every gas filling,

## calldata_dispatch_mods

and, when the calldata is dispatched to function `f` with arguments `vals`,

## gas_source_exempt_mods

that function's source run does not stop with one of the listed errors for
any gas filling,

## LENGTH

and the run's call trace has fewer than 2⁶⁴ entries,

## frame_raises

then the frame does not run out of gas.
