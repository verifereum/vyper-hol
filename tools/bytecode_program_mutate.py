"""Type-preserving mutations of Vyper function bodies, located by the annotated AST.

Edits stay inside function bodies, so a mutant keeps its contract's ABI and any
recorded calls still apply. The pinned compiler decides whether a mutant is valid.
"""
from __future__ import annotations

from dataclasses import dataclass
import json
from random import Random

__all__ = ["ContractSites", "mutate"]

Json = dict[str, "Json"] | list["Json"] | str | int | float | bool | None

_TOKENS = {
    "Eq": "==", "NotEq": "!=", "Lt": "<", "LtE": "<=", "Gt": ">", "GtE": ">=",
    "In": "in", "NotIn": "not in", "Add": "+", "Sub": "-", "Mult": "*", "FloorDiv": "//",
    "Mod": "%", "Pow": "**", "Div": "/", "BitAnd": "&", "BitOr": "|", "BitXor": "^",
    "LShift": "<<", "RShift": ">>", "And": "and", "Or": "or",
}
_FAMILIES = (
    ("==", "!=", "<", "<=", ">", ">="), ("in", "not in"), ("+", "-", "*", "//", "%", "**"),
    ("&", "|", "^"), ("<<", ">>"), ("and", "or"),
)
_DECIMAL_FAMILY = ("+", "-", "*", "/", "%")
# Children that are not rvalues of the enclosing function body.
_NOT_RVALUES = frozenset({"type", "folded_value", "getter_base", "target", "annotation", "op"})
# Dropping or copying these mostly fails to compile: a missing exit, a missing
# or repeated declaration, unreachable code.
_NOT_DROPPED = frozenset({"Pass", "Return", "Raise", "AnnAssign"})
_NOT_DUPLICATED = frozenset({"Break", "Continue"})
# Literal range arguments change only through _bound: the interpreter builds a
# range's whole list, so a huge literal bound exhausts memory.
_MAX_BOUND = 2 ** 16


def _is_decimal(type_json: Json) -> bool:
    match type_json:
        case {"typeclass": "decimal"}:
            return True
    return False


def _spelling(type_json: Json) -> str | None:
    match type_json:
        case {"typeclass": "integer" | "bytes_m" | "decimal" | "struct" | "flag" | "interface",
              "name": str(name)}:
            return name
        case {"typeclass": "bytes", "length": int(length)}:
            return f"Bytes[{length}]"
        case {"typeclass": "string", "length": int(length)}:
            return f"String[{length}]"
        case {"typeclass": "dynamic_array" | "static_array" as kind, "length": int(length),
              "value_type": item}:
            inner = _spelling(item)
            if inner is None:
                return None
            return f"DynArray[{inner}, {length}]" if kind == "dynamic_array" else f"{inner}[{length}]"
        case {"typeclass": _}:
            return None
        case {"name": "bool" | "address" as name}:
            return name
    return None


@dataclass(frozen=True)
class _ValueType:
    key: str
    constants: tuple[str, ...]

    @classmethod
    def parse(cls, type_json: Json) -> _ValueType | None:
        key = json.dumps(type_json, sort_keys=True)
        match type_json:
            case {"typeclass": "tuple"}:
                return cls(key, ())
        spelling = _spelling(type_json)
        if spelling is None:
            return None
        match type_json:
            case {"typeclass": "integer", "is_signed": bool(signed)}:
                extremes = (f"max_value({spelling})", f"min_value({spelling})",
                            f"max_value({spelling}) - 1", "1")
                extras = extremes + ("-1",) if signed else extremes
            case {"typeclass": "decimal"}:
                extras = ("1.0", "-1.0", "max_value(decimal)", "min_value(decimal)")
            case {"typeclass": "bytes_m", "m": int(width)}:
                extras = ("0x" + "ff" * width,)
            case {"typeclass": "bytes"}:
                extras = ('b"\\xff"',)
            case {"typeclass": "string"}:
                extras = ('"a"',)
            case {"name": "bool"}:
                extras = ("True", "False")
            case {"name": "address"}:
                extras = ("self", "msg.sender")
            case _:
                extras = ()
        return cls(key, (f"empty({spelling})", *extras))


@dataclass(frozen=True)
class _Span:
    start: int
    end: int

    @classmethod
    def of(cls, node: Json) -> _Span:
        match node:
            case {"src": str(src)}:
                start, length, _ = src.split(":")
                return cls(int(start), int(start) + int(length))
        raise ValueError(f"annotated AST node without a source span: {node!r}")


@dataclass(frozen=True)
class _Edit:
    start: int
    end: int
    text: str

    def overlaps(self, other: _Edit) -> bool:
        return self.start <= other.end and other.start <= self.end


@dataclass(frozen=True)
class _Expression:
    span: _Span
    type: _ValueType


@dataclass(frozen=True)
class _Operator:
    tokens: tuple[_Span, ...]
    token: str
    family: tuple[str, ...]


@dataclass(frozen=True)
class _Bound:
    span: _Span
    value: int


@dataclass(frozen=True)
class _Statement:
    lines: _Span
    indent: str
    sole: bool
    duplicable: bool


@dataclass(frozen=True)
class _Function:
    expressions: tuple[_Expression, ...]
    conditions: tuple[_Span, ...]
    operators: tuple[_Operator, ...]
    bounds: tuple[_Bound, ...]
    statements: tuple[_Statement, ...]

    def propose(self, source: str, rng: Random) -> list[_Edit]:
        kinds = [kind for kind, sites in (
            (self._swap, self.expressions), (self._constant, self.expressions),
            (self._negate, self.conditions), (self._operator, self.operators),
            (self._bound, self.bounds), (self._drop, self.statements),
            (self._duplicate, self._duplicable()),
        ) if sites]
        return rng.choice(kinds)(source, rng) if kinds else []

    def _duplicable(self) -> list[_Statement]:
        return [statement for statement in self.statements if statement.duplicable]

    def _swap(self, source: str, rng: Random) -> list[_Edit]:
        target = rng.choice(self.expressions)
        text = source[target.span.start:target.span.end]
        donors = [donor for donor in self.expressions if donor.type == target.type
                  and source[donor.span.start:donor.span.end] != text]
        if not donors:
            return []
        donor = rng.choice(donors).span
        return [_Edit(target.span.start, target.span.end, "(" + source[donor.start:donor.end] + ")")]

    def _constant(self, source: str, rng: Random) -> list[_Edit]:
        target = rng.choice(self.expressions)
        text = source[target.span.start:target.span.end]
        options = [constant for constant in target.type.constants if constant != text]
        if not options:
            return []
        return [_Edit(target.span.start, target.span.end, f"({rng.choice(options)})")]

    def _negate(self, source: str, rng: Random) -> list[_Edit]:
        test = rng.choice(self.conditions)
        return [_Edit(test.start, test.end, "not (" + source[test.start:test.end] + ")")]

    def _operator(self, source: str, rng: Random) -> list[_Edit]:
        operator = rng.choice(self.operators)
        token = rng.choice([token for token in operator.family if token != operator.token])
        return [_Edit(span.start, span.end, token) for span in operator.tokens]

    def _bound(self, source: str, rng: Random) -> list[_Edit]:
        bound = rng.choice(self.bounds)
        value = bound.value
        options = sorted({option for option in (0, 1, value + 1, 2 * value, value - 1)
                          if 0 <= option <= _MAX_BOUND} - {value})
        return [_Edit(bound.span.start, bound.span.end, str(rng.choice(options)))]

    def _drop(self, source: str, rng: Random) -> list[_Edit]:
        statement = rng.choice(self.statements)
        lines = statement.lines
        return [_Edit(lines.start, lines.end, statement.indent + "pass\n" if statement.sole else "")]

    def _duplicate(self, source: str, rng: Random) -> list[_Edit]:
        lines = rng.choice(self._duplicable()).lines
        return [_Edit(lines.end, lines.end, source[lines.start:lines.end])]


class _Collector:
    def __init__(self, source: str) -> None:
        self.source = source
        self.expressions: list[_Expression] = []
        self.conditions: list[_Span] = []
        self.operators: list[_Operator] = []
        self.bounds: list[_Bound] = []
        self.statements: list[_Statement] = []

    def function(self) -> _Function:
        return _Function(tuple(self.expressions), tuple(self.conditions), tuple(self.operators),
                         tuple(self.bounds), tuple(self.statements))

    def body(self, statements: list[Json]) -> None:
        for statement in statements:
            self.statement(statement, sole=len(statements) == 1)

    def statement(self, node: Json, *, sole: bool) -> None:
        self._lines(node, sole=sole)
        match node:
            case {"ast_type": "If", "test": test, "body": list(body), "orelse": list(orelse)}:
                self.conditions.append(_Span.of(test))
                self.expression(test)
                self.body(body)
                self.body(orelse)
            case {"ast_type": "Assert", "test": test, "msg": message}:
                self.conditions.append(_Span.of(test))
                self.expression(test)
                self.expression(message)
            case {"ast_type": "For", "iter": {"ast_type": "Call", "func": {"ast_type": "Name", "id": "range"},
                                              "args": list(args), "keywords": list(keywords)},
                  "body": list(body)}:
                for argument in args + keywords:
                    self._range_argument(argument)
                self.body(body)
            case {"ast_type": "For", "iter": iterator, "body": list(body)}:
                self.expression(iterator)
                self.body(body)
            case {"ast_type": "AugAssign", "target": {"type": target_type} as target,
                  "op": {"ast_type": str(op)}, "value": value}:
                self._operator([target, value], op, decimal=_is_decimal(target_type), suffix="=")
                self.expression(value)
            case {"ast_type": "Assign" | "AnnAssign" | "Return" | "Expr" | "Log", "value": value}:
                self.expression(value)
            case {"ast_type": "Raise", "exc": exception}:
                self.expression(exception)

    def expression(self, node: Json) -> None:
        if not isinstance(node, dict):
            return
        match node:
            case {"type": {"type_t": _}}:
                return
            case {"type": type_json}:
                value_type = _ValueType.parse(type_json)
                if value_type is not None:
                    self.expressions.append(_Expression(_Span.of(node), value_type))
        match node:
            case {"ast_type": "Compare", "left": left, "op": {"ast_type": str(op)}, "right": right}:
                self._operator([left, right], op, decimal=False)
            case {"ast_type": "BinOp", "left": left, "op": {"ast_type": str(op)}, "right": right,
                  "type": type_json}:
                self._operator([left, right], op, decimal=_is_decimal(type_json))
            case {"ast_type": "BoolOp", "op": {"ast_type": str(op)}, "values": list(values)}:
                self._operator(values, op, decimal=False)
            case {"ast_type": "IfExp", "test": test}:
                self.conditions.append(_Span.of(test))
        for key, child in node.items():
            if key in _NOT_RVALUES:
                continue
            for item in child if isinstance(child, list) else [child]:
                self.expression(item)

    def _operator(self, operands: list[Json], op: str, *, decimal: bool, suffix: str = "") -> None:
        token = _TOKENS[op]
        tokens = []
        for left, right in zip(operands, operands[1:]):
            start, end = _Span.of(left).end, _Span.of(right).start
            gap = self.source[start:end]
            core = gap.strip(" \t\r\n()\\")
            if core != token + suffix:
                return
            offset = start + gap.index(core)
            tokens.append(_Span(offset, offset + len(token)))
        family = (_DECIMAL_FAMILY if decimal and token in _DECIMAL_FAMILY
                  else next(family for family in _FAMILIES if token in family))
        self.operators.append(_Operator(tuple(tokens), token, family))

    def _range_argument(self, node: Json) -> None:
        match node:
            case {"ast_type": "keyword", "value": value}:
                self._range_argument(value)
            case {"ast_type": "Int", "value": int(literal)}:
                self.bounds.append(_Bound(_Span.of(node), literal))
            case _:
                self.expression(node)

    def _lines(self, node: Json, *, sole: bool) -> None:
        span = _Span.of(node)
        start = self.source.rfind("\n", 0, span.start) + 1
        indent = self.source[start:span.start]
        newline = self.source.find("\n", span.end)
        tail = self.source[span.end:newline].strip()
        if (indent.strip() or newline < 0 or (tail and not tail.startswith("#"))
                or self.source.startswith("elif", span.start)):
            return
        match node:
            case {"ast_type": str(kind)} if kind not in _NOT_DROPPED:
                self.statements.append(_Statement(_Span(start, newline + 1), indent, sole,
                                                  kind not in _NOT_DUPLICATED))


@dataclass(frozen=True)
class ContractSites:
    """Mutation sites of each function body in one contract's source."""
    functions: tuple[_Function, ...]

    @classmethod
    def parse(cls, source: str, annotated_ast: Json) -> ContractSites:
        match annotated_ast:
            case {"ast": {"ast_type": "Module", "body": list(body)}}:
                pass
            case _:
                raise ValueError("annotated AST without a module body")
        functions = []
        for node in body:
            match node:
                case {"ast_type": "FunctionDef", "body": list(statements)}:
                    collector = _Collector(source)
                    collector.body(statements)
                    functions.append(collector.function())
        return cls(tuple(functions))


def mutate(source: str, sites: ContractSites, rng: Random) -> str:
    """Apply up to four non-overlapping edits drawn from rng; unchanged when nothing applies."""
    if not sites.functions:
        return source
    wanted = rng.randint(1, 4)
    edits: list[_Edit] = []
    applied = 0
    for _ in range(8 * wanted):
        if applied == wanted:
            break
        proposal = rng.choice(sites.functions).propose(source, rng)
        if proposal and not any(edit.overlaps(other) for edit in proposal for other in edits):
            edits.extend(proposal)
            applied += 1
    for edit in sorted(edits, key=lambda edit: edit.start, reverse=True):
        source = source[:edit.start] + edit.text + source[edit.end:]
    return source
