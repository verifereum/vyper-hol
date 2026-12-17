"""Read-only state capture from the pinned py-evm backend."""

from collections.abc import Iterable, Iterator
from copy import copy
from dataclasses import dataclass

import rlp
from eth.abc import DatabaseAPI, StateAPI
from eth.constants import BLANK_ROOT_HASH, EMPTY_SHA3
from eth.db.accesslog import KeyAccessLoggerAtomicDB
from eth.db.account import AccountDB
from eth.db.batch import BatchDB
from eth.db.journal import DELETE_WRAPPED, REVERT_TO_WRAPPED, JournalDB
from eth.rlp.accounts import Account
from eth_hash.auto import keccak
from eth_typing import Address
from eth_utils import int_to_big_endian
from trie import HexaryTrie
from trie.iter import NodeIterator

__all__ = ["Snapshot", "SnapshotAccountDB", "capture"]


def _without_access_log(db: DatabaseAPI) -> DatabaseAPI:
    # Copy the wrapper, keeping its pending writes and bypassing the logger on reads.
    if isinstance(db, BatchDB):
        batch = copy(db)
        batch.wrapped_db = _without_access_log(db.wrapped_db)
        return batch
    if isinstance(db, JournalDB):
        journal = copy(db)
        journal._wrapped_db = _without_access_log(db._wrapped_db)
        return journal
    if isinstance(db, KeyAccessLoggerAtomicDB):
        return db.wrapped_db
    return db


def _overlay(values: dict[bytes, bytes], db: JournalDB) -> None:
    journal = db._journal
    if journal._ignore_wrapped_db:
        values.clear()
    for key, value in journal._current_values.items():
        if value is DELETE_WRAPPED or value is REVERT_TO_WRAPPED:
            values.pop(key, None)
        else:
            values[key] = value


def _leaves(db: DatabaseAPI, root: bytes) -> Iterator[tuple[bytes, bytes]]:
    return NodeIterator(HexaryTrie(_without_access_log(db), root_hash=root)).items()


class SnapshotAccountDB(AccountDB):
    """AccountDB with monotone write preimages, retained across persist and revert."""

    def __init__(self, db, state_root=BLANK_ROOT_HASH):
        self._snapshot_addresses = {}
        self._snapshot_slots = {}
        super().__init__(db, state_root)

    def _remember_address(self, address):
        self._snapshot_addresses[keccak(address)] = address

    def _set_account(self, address, account):
        super()._set_account(address, account)
        self._remember_address(address)

    def set_storage(self, address, slot, value):
        super().set_storage(address, slot, value)
        self._remember_address(address)
        self._snapshot_slots.setdefault(address, {})[keccak(slot.to_bytes(32, "big"))] = slot


@dataclass(frozen=True)
class Slot:
    slot: int
    value: int


@dataclass(frozen=True)
class TransientSlot(Slot):
    address: str


@dataclass
class AccountSnapshot:
    address: str
    balance: int
    nonce: int
    code: str
    storage: list[Slot]


@dataclass(frozen=True)
class Log:
    address: str
    topics: list[str]
    data: str


@dataclass(frozen=True)
class Snapshot:
    schema_version: int
    accounts: list[AccountSnapshot]
    transient_storage: list[TransientSlot]
    logs: list[Log]


def _storage(account_db, address, account) -> list[Slot]:
    store = account_db._account_stores.get(address)
    if store is None:
        db = account_db._raw_store_db
        root = account.storage_root
    else:
        lookup = store._storage_lookup
        if lookup._write_trie is None:
            db, root = lookup._db, lookup._starting_root_hash
        else:
            db, root = lookup._write_trie.db, lookup._write_trie.root_hash

    preimages = account_db._snapshot_slots.get(address, {})
    values = {int_to_big_endian(preimages[hashed]): encoded
              for hashed, encoded in _leaves(db, root)}
    if store is not None:
        _overlay(values, store._locked_changes)
        _overlay(values, store._journal_storage)

    result = []
    for key, encoded in values.items():
        slot = int.from_bytes(key, "big")
        value = rlp.decode(encoded, sedes=rlp.sedes.big_endian_int) if encoded else 0
        if value:
            result.append(Slot(slot, value))
    return sorted(result, key=lambda entry: entry.slot)


def _transient(state) -> list[TransientSlot]:
    # Do not access state.transient_storage: that property initializes it on read.
    transient = getattr(state, "_transient_storage", None)
    if transient is None:
        return []
    db = transient._db
    values = dict(db._wrapped_db.kv_store)
    _overlay(values, db)
    result = []
    for key, encoded in values.items():
        value = int.from_bytes(encoded, "big")
        if value:
            result.append(TransientSlot(int.from_bytes(key[20:], "big"), value,
                                        "0x" + key[:20].hex()))
    return sorted(result, key=lambda entry: (entry.address, entry.slot))


def capture(state: StateAPI, logs: Iterable[tuple[Address, tuple[int, ...], bytes]]) -> Snapshot:
    """Export detached canonical state and cumulative committed raw EVM log triples."""
    account_db = state._account_db
    code_db = _without_access_log(account_db._journaldb)
    values = {
        account_db._snapshot_addresses[hashed]: encoded
        for hashed, encoded in _leaves(account_db._batchtrie, account_db.state_root)
    }
    _overlay(values, account_db._journaltrie)

    accounts = []
    # A storage write need not create an encoded account until make_state_root().
    for address in sorted(values.keys() | account_db._account_stores.keys()):
        encoded = values.get(address)
        account = rlp.decode(encoded, sedes=Account) if encoded else Account()
        storage = _storage(account_db, address, account)
        code = b"" if account.code_hash == EMPTY_SHA3 else code_db[account.code_hash]
        if account.balance or account.nonce or code or storage:
            accounts.append(AccountSnapshot("0x" + address.hex(), account.balance, account.nonce,
                                            code.hex(), storage))
    entries = [Log("0x" + address.hex(), [f"{topic:064x}" for topic in topics], data.hex())
               for address, topics, data in logs]
    return Snapshot(1, accounts, _transient(state), entries)
