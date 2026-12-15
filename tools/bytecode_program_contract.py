"""Seeded contract-level witnesses for the Vyper state fuzzer."""

from __future__ import annotations

from dataclasses import dataclass
import random

__all__ = ["ENTRY", "ContractShape", "shape"]

ENTRY = "state_contract_case"


@dataclass(frozen=True)
class ContractShape:
    source: str
    constructor: str = ""


_EVENT = ContractShape(f"""
event ContractUpdated:
    sender: indexed(address)
    item: uint8

@external
def {ENTRY}(item: uint8):
    log ContractUpdated(sender=msg.sender, item=item)
""")

_FLAGS = ContractShape(f"""
flag ContractPermission:
    READ
    WRITE

@external
@pure
def {ENTRY}(write: bool) -> (bool, bool):
    selected: ContractPermission = ContractPermission.READ
    if write:
        selected = selected | ContractPermission.WRITE
    return ContractPermission.WRITE in selected, ContractPermission.WRITE not in selected
""")

_TRANSIENT = ContractShape(f"""
state_contract_scratch: transient(uint8)

@external
def {ENTRY}(item: uint8) -> (uint8, uint8):
    previous: uint8 = self.state_contract_scratch
    self.state_contract_scratch = item
    return previous, self.state_contract_scratch
""")

_ENVIRONMENT = ContractShape(f"""
@external
@payable
def {ENTRY}() -> (uint256, uint256, address, address, address, uint256, uint256, uint256):
    return block.number, block.timestamp, block.coinbase, msg.sender, tx.origin, self.balance, msg.value, block.blobbasefee
""")

_ARRAYS = ContractShape(f"""
state_contract_rows: DynArray[DynArray[uint8, 4], 3]

@external
def {ENTRY}(row: uint8, item: uint8) -> (DynArray[DynArray[uint8, 4], 3], DynArray[DynArray[uint8, 4], 3]):
    index: uint256 = convert(row, uint256) % 2
    self.state_contract_rows = [[1], [2]]
    self.state_contract_rows[index].extend([5, 6])
    self.state_contract_rows[index][1] = item
    if item == max_value(uint8):
        self.state_contract_rows[index].extend([8, 9])
    local_rows: DynArray[DynArray[uint8, 4], 3] = self.state_contract_rows
    local_rows[index].extend([7])
    local_rows[index][0] = item
    if item == 0:
        local_rows[index].append(8)
    elif item == 1:
        local_rows[index].pop()
    return self.state_contract_rows, local_rows
""")

_INTERFACE = ContractShape(f"""
interface ContractPeer:
    def state_contract_write(item: uint8) -> uint256: payable
    def state_contract_read() -> uint256: view

state_contract_stored: uint256

@external
@payable
def state_contract_write(item: uint8) -> uint256:
    self.state_contract_stored = convert(item, uint256)
    return self.state_contract_stored

@external
@view
def state_contract_read() -> uint256:
    return self.state_contract_stored

@external
@payable
def {ENTRY}(item: uint8, deterministic: bool) -> (uint256, uint256):
    target: address = create_copy_of(self)
    if deterministic:
        target = create_copy_of(self, salt=convert(convert(item, uint256), bytes32))
    written: uint256 = extcall ContractPeer(target).state_contract_write(item, value=msg.value)
    return written, staticcall ContractPeer(target).state_contract_read()
""")

_RAW_CALL = ContractShape(f"""
@external
@pure
def state_contract_raw_peer(item: uint8, fail: bool) -> uint256:
    assert not fail
    return convert(item, uint256) + 1

@external
def {ENTRY}(item: uint8, mode: uint8, fail: bool) -> (bool, uint256):
    target: address = create_copy_of(self)
    data: Bytes[68] = abi_encode(item, fail, method_id=method_id("state_contract_raw_peer(uint8,bool)"))
    reply: Bytes[32] = empty(Bytes[32])
    success: bool = True
    if mode % 3 == 0:
        success, reply = raw_call(target, data, max_outsize=32, revert_on_failure=False)
    elif mode % 3 == 1:
        success, reply = raw_call(target, data, max_outsize=32, is_static_call=True, revert_on_failure=False)
    else:
        success, reply = raw_call(target, data, max_outsize=32, is_delegate_call=True, revert_on_failure=False)
    if success:
        return True, abi_decode(reply, uint256)
    return False, 0
""")

_LOCK = ContractShape(f"""
@external
@nonreentrant
def state_contract_locked():
    pass

@external
@nonreentrant
def {ENTRY}() -> bool:
    return raw_call(self, method_id("state_contract_locked()"), revert_on_failure=False)
""")

_PROXY = ContractShape(f"""
interface ContractView:
    def state_contract_read(item: uint8) -> uint256: view

@external
@pure
def state_contract_read(item: uint8) -> uint256:
    return convert(item, uint256) + 1

@external
def {ENTRY}(item: uint8) -> (address, uint256):
    target: address = create_minimal_proxy_to(self)
    return target, staticcall ContractView(target).state_contract_read(item)
""")

_CREATED = ContractShape(fr"""
@external
def {ENTRY}(nonce: uint256, deterministic: bool) -> address:
    initcode: Bytes[5] = b"\x60\x01\x60\x00\xf3"
    if deterministic:
        return raw_create(initcode, salt=convert(nonce, bytes32), revert_on_failure=False)
    return raw_create(initcode)
""")

# The creation code returns an EIP-5202 preamble followed by initcode that
# deploys a one-byte STOP program.
_BLUEPRINT = ContractShape(fr"""
@external
def {ENTRY}(nonce: uint256, deterministic: bool) -> address:
    blueprint: address = raw_create(b"\x67\xfe\x71\x00\x60\x01\x60\x00\xf3\x60\x00\x52\x60\x08\x60\x18\xf3")
    if deterministic:
        return create_from_blueprint(blueprint, salt=convert(nonce, bytes32))
    return create_from_blueprint(blueprint)
""")


def shape(seed: str) -> ContractShape:
    rng = random.Random(f"{seed}:contract")
    constant = ContractShape(f"""
STATE_CONTRACT_SALT: constant(uint256) = {rng.randint(1, 32)}
state_contract_offset: immutable(uint256)

@external
@view
def {ENTRY}(item: uint8) -> uint256:
    return state_contract_offset + STATE_CONTRACT_SALT + convert(item, uint256)
""", "    state_contract_offset = initial + STATE_CONTRACT_SALT\n")
    return rng.choice((_EVENT, _FLAGS, constant, _TRANSIENT, _ENVIRONMENT,
                       _ARRAYS, _INTERFACE, _RAW_CALL, _LOCK, _PROXY, _CREATED, _BLUEPRINT))
