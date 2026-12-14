#!/usr/bin/env python3
"""Turn exported upstream Vyper tests into state-fuzzer seed scenarios.

A test qualifies when its traces, fixtures included, deploy exactly one
single-file contract from source and every call goes to that contract through a
function in its ABI. Each seed folder holds source.vy and calls.json in the
format the fuzzer's --source/--calls and --mutate read.
"""
from __future__ import annotations

import argparse
from collections import Counter
from enum import Enum
import hashlib
from pathlib import Path
from typing import Annotated, Literal

from eth_abi import decode
from eth_abi.exceptions import DecodingError
from eth_utils import keccak
from pydantic import BaseModel, ConfigDict, Field, JsonValue, TypeAdapter

Decoded = bool | int | str | bytes | tuple["Decoded", ...]

__all__ = ["Seed", "SeedCall", "Skip", "extract_seeds", "main"]

EXPORT_ROOT = "vyper-test-exports"


class _Model(BaseModel):
    model_config = ConfigDict(extra="ignore", frozen=True)


class AbiParam(_Model):
    type: str
    components: tuple[AbiParam, ...] = ()

    @property
    def canonical(self) -> str:
        if self.type.startswith("tuple"):
            inner = ",".join(component.canonical for component in self.components)
            return f"({inner}){self.type.removeprefix('tuple')}"
        return self.type

    @property
    def decimal(self) -> bool:
        return "fixed" in self.type or any(component.decimal for component in self.components)

    def json_value(self, value: Decoded) -> JsonValue:
        """eth_abi's decoded value in the fuzzer's plan form: bytes as 0x hex."""
        if self.type.endswith("]"):
            element = self.model_copy(update={"type": self.type[:self.type.rindex("[")]})
            return [element.json_value(item) for item in value]
        if self.type == "tuple":
            return [component.json_value(item) for component, item in zip(self.components, value)]
        if self.type.startswith("bytes"):
            return "0x" + value.hex()
        return value


class AbiEntry(_Model):
    type: str
    name: str = ""
    inputs: tuple[AbiParam, ...] = ()

    @property
    def selector(self) -> bytes:
        return keccak(text=f"{self.name}({','.join(param.canonical for param in self.inputs)})")[:4]

    def arguments(self, encoded: bytes) -> list[JsonValue]:
        values = decode([param.canonical for param in self.inputs], encoded)
        return [param.json_value(value) for param, value in zip(self.inputs, values)]


class SolcSource(_Model):
    pass


class SolcJson(_Model):
    sources: dict[str, SolcSource]


class Deployment(_Model):
    trace_type: Literal["deployment"]
    deployment_type: str
    deployment_succeeded: bool
    deployed_address: str | None
    source_code: str | None
    annotated_ast: JsonValue
    solc_json: SolcJson | None
    contract_abi: tuple[AbiEntry, ...]
    calldata: str | None
    value: int


class CallArgs(_Model):
    to: str
    calldata: str
    value: int


class Call(_Model):
    trace_type: Literal["call"]
    call_args: CallArgs


class OtherTrace(_Model):
    trace_type: Literal["set_balance", "clear_transient_storage"]


Trace = Annotated[Deployment | Call | OtherTrace, Field(discriminator="trace_type")]


class Item(_Model):
    item_type: Literal["test", "fixture"]
    deps: tuple[str, ...] = ()
    traces: tuple[Trace, ...]


_ITEMS = TypeAdapter(dict[str, Item])


class Skip(Enum):
    NO_DEPLOYMENT = "no deployment"
    SEVERAL_DEPLOYMENTS = "several deployments"
    NOT_SOURCE = "not deployed from source"
    DEPLOYMENT_FAILED = "deployment failed"
    IMPORTS = "imports other modules"
    DECIMAL_ABI = "decimal ABI type"
    STATE_SETUP = "balance or transient-storage setup"
    OTHER_TARGET = "call to another account"
    RAW_CALL = "raw, fallback or non-canonical call"
    READS_GAS = "reads msg.gas or msg.mana"
    RAW_RETURN = "raw_return output"
    DUPLICATE = "duplicate of an earlier seed"


def _unreplayable(node: JsonValue) -> Skip | None:
    """The reference records neither gas readings nor how to decode @raw_return output."""
    match node:
        case {"ast_type": "Attribute", "value": {"ast_type": "Name", "id": "msg"}, "attr": "gas" | "mana"}:
            return Skip.READS_GAS
        case {"ast_type": "Name", "id": "raw_return"}:
            return Skip.RAW_RETURN
        case dict():
            children = list(node.values())
        case list():
            children = node
        case _:
            return None
    return next((skip for child in children if (skip := _unreplayable(child))), None)


class SeedCall(_Model):
    function: str
    args: list[JsonValue]
    value: int


class Seed(_Model):
    test: str
    source: str
    constructor_args: list[JsonValue]
    deployment_value: int
    calls: tuple[SeedCall, ...]

    def write(self, directory: Path) -> None:
        directory.mkdir()
        (directory / "source.vy").write_text(self.source)
        (directory / "calls.json").write_text(self.model_dump_json(
            include={"constructor_args", "deployment_value", "calls"}, indent=2) + "\n")


class _Exports:
    def __init__(self, root: Path) -> None:
        self.items: dict[str, Item] = {}
        for path in sorted(root.rglob("*.json")):
            prefix = f"{EXPORT_ROOT}/{path.relative_to(root).as_posix()}"
            for name, item in _ITEMS.validate_json(path.read_bytes()).items():
                self.items[f"{prefix}/{name}"] = item

    def traces(self, key: str) -> list[Trace]:
        item = self.items[key]
        file = key.rpartition(".json/")[0] + ".json"
        resolved: list[Trace] = []
        for dep in item.deps:
            resolved += self.traces(dep if dep in self.items else f"{file}/{dep}")
        return resolved + list(item.traces)

    def seed(self, key: str) -> Seed | Skip:
        traces = self.traces(key)
        deployments = [trace for trace in traces if isinstance(trace, Deployment)]
        if not deployments:
            return Skip.NO_DEPLOYMENT
        if len(deployments) > 1:
            return Skip.SEVERAL_DEPLOYMENTS
        deployment = deployments[0]
        if deployment.deployment_type != "source":
            return Skip.NOT_SOURCE
        if not deployment.deployment_succeeded:
            return Skip.DEPLOYMENT_FAILED
        if len(deployment.solc_json.sources) != 1:
            return Skip.IMPORTS
        unreplayable = _unreplayable(deployment.annotated_ast)
        if unreplayable:
            return unreplayable
        abi = deployment.contract_abi
        if any(param.decimal for entry in abi for param in entry.inputs):
            return Skip.DECIMAL_ABI
        if any(isinstance(trace, OtherTrace) for trace in traces):
            return Skip.STATE_SETUP
        functions = {entry.selector: entry for entry in abi if entry.type == "function"}
        constructor = next((entry for entry in abi if entry.type == "constructor"), AbiEntry(type="constructor"))
        calls = []
        for call in (trace.call_args for trace in traces if isinstance(trace, Call)):
            if call.to != deployment.deployed_address:
                return Skip.OTHER_TARGET
            data = bytes.fromhex(call.calldata)
            function = functions.get(data[:4])
            if function is None:
                return Skip.RAW_CALL
            try:
                arguments = function.arguments(data[4:])
            except (DecodingError, OverflowError):
                return Skip.RAW_CALL
            calls.append(SeedCall(function=function.name, args=arguments, value=call.value))
        try:
            constructor_args = constructor.arguments(bytes.fromhex(deployment.calldata or ""))
        except (DecodingError, OverflowError):
            return Skip.RAW_CALL
        return Seed(test=key, source=deployment.source_code, constructor_args=constructor_args,
                    deployment_value=deployment.value, calls=tuple(calls))


def extract_seeds(exports: Path) -> tuple[list[Seed], Counter[Skip]]:
    loaded = _Exports(exports)
    seeds: list[Seed] = []
    skipped: Counter[Skip] = Counter()
    seen: set[str] = set()
    for key, item in loaded.items.items():
        if item.item_type != "test":
            continue
        outcome = loaded.seed(key)
        if isinstance(outcome, Skip):
            skipped[outcome] += 1
            continue
        digest = hashlib.sha256(outcome.model_dump_json(exclude={"test"}).encode()).hexdigest()
        if digest in seen:
            skipped[Skip.DUPLICATE] += 1
            continue
        seen.add(digest)
        seeds.append(outcome)
    return seeds, skipped


class Summary(_Model):
    seeds: dict[str, str]
    skipped: dict[str, int]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path, help="vyper-test-exports directory")
    parser.add_argument("--out", type=Path, required=True, help="new seed directory")
    args = parser.parse_args(argv)
    seeds, skipped = extract_seeds(args.exports)
    args.out.mkdir(parents=True)
    for index, seed in enumerate(seeds):
        seed.write(args.out / f"seed_{index:05d}")
    summary = Summary(seeds={f"seed_{index:05d}": seed.test for index, seed in enumerate(seeds)},
                      skipped={skip.value: count for skip, count in skipped.most_common()})
    (args.out / "seeds.json").write_text(summary.model_dump_json(indent=2) + "\n")
    print(f"{len(seeds)} seeds; skipped: {summary.skipped}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
