import pytest


def test_unbounded_returns_from_literals(get_contract) -> None:
    code = """
@external
def foo() -> Bytes[INF]:
    return b"hello"

@external
def bar() -> String[INF]:
    return "world"
"""
    contract = get_contract(code)
    assert contract.foo() == b"hello"
    assert contract.bar() == "world"


@pytest.mark.parametrize(
    ("return_type", "expected", "decorator"),
    [
        pytest.param("Bytes", b"", "@view", id="empty-view"),
        pytest.param("Bytes", b"", "@pure", id="empty-pure"),
        pytest.param("Bytes", b"mutable bytes", "", id="nonpayable"),
        pytest.param("Bytes", b"json abi bytes", "@view", id="bytes-view"),
        pytest.param("Bytes", b"external bytes", "@view", id="bytes-roundtrip"),
        pytest.param("String", "json abi string", "@view", id="string-view"),
        pytest.param("String", "external string", "@view", id="string-roundtrip"),
    ],
)
def test_unbounded_return_from_literal(
    get_contract, return_type: str, expected: bytes | str, decorator: str
) -> None:
    code = f"""
@external
{decorator}
def data() -> {return_type}[INF]:
    return {expected!r}
"""
    assert get_contract(code).data() == expected


def test_unbounded_return_from_large_bounded_argument(get_contract) -> None:
    code = """
@external
@view
def data(x: Bytes[2001]) -> Bytes[INF]:
    return x
"""
    payload = bytes((i * 31) % 256 for i in range(2001))
    assert get_contract(code).data(payload) == payload


@pytest.mark.parametrize(
    ("code", "args", "expected"),
    [
        pytest.param(
            """
@external
def read(item: String[8]) -> String[INF]:
    return item
""",
            ("cat",),
            "cat",
            id="argument",
        ),
        pytest.param(
            """
@external
def read() -> String[INF]:
    item: String[8] = "stored"
    return item
""",
            (),
            "stored",
            id="local",
        ),
        pytest.param(
            """
item: Bytes[8]

@deploy
def __init__():
    self.item = b"stored"

@external
@view
def read() -> Bytes[INF]:
    return self.item
""",
            (),
            b"stored",
            id="state",
        ),
        pytest.param(
            """
@external
def read(items: DynArray[Bytes[4], 2], index: uint256) -> Bytes[INF]:
    return items[index]
""",
            ([b"a", b"bc"], 1),
            b"bc",
            id="subscript",
        ),
        pytest.param(
            """
struct Item:
    value: String[8]

@external
def read(item: Item) -> String[INF]:
    return item.value
""",
            (("cat",),),
            "cat",
            id="field",
        ),
        pytest.param(
            """
@internal
@pure
def chosen(item: Bytes[8]) -> Bytes[8]:
    return item

@external
@pure
def read(item: Bytes[8]) -> Bytes[INF]:
    return self.chosen(item)
""",
            (b"round",),
            b"round",
            id="internal-call",
        ),
        pytest.param(
            """
@external
def read(item: String[4]) -> Bytes[INF]:
    return convert(item, Bytes[4])
""",
            ("cat",),
            b"cat",
            id="convert",
        ),
        pytest.param(
            """
@external
def read(items: DynArray[Bytes[4], 2]) -> Bytes[INF]:
    buffer: DynArray[Bytes[4], 2] = items
    return buffer.pop()
""",
            ([b"ab", b"cd"],),
            b"cd",
            id="pop",
        ),
    ],
)
def test_unbounded_return_from_bounded_expression(
    get_contract,
    code: str,
    args: tuple[bytes | str | int | list[bytes] | tuple[str], ...],
    expected: bytes | str,
) -> None:
    assert get_contract(code).read(*args) == expected


def test_unbounded_return_from_bounded_external_call(get_contract) -> None:
    target = get_contract("""
@external
@view
def bounded() -> String[8]:
    return "cat"
""")
    caller = get_contract("""
interface Target:
    def bounded() -> String[8]: view

@external
@view
def read(target: address) -> String[INF]:
    return staticcall Target(target).bounded()
""")
    assert caller.read(target.address) == "cat"
