import constlib

WORD: constant(String[8]) = "cat"
EMPTY: constant(Bytes[4]) = empty(Bytes[4])

@external
@pure
def text() -> String[INF]:
    return WORD

@external
@pure
def data() -> Bytes[INF]:
    return constlib.DATA

@external
@pure
def empty_data() -> Bytes[INF]:
    return EMPTY
