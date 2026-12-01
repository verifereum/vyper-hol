import lib


@internal
def pop() -> uint256:
    return 9


@external
def f() -> uint256:
    return lib.pop()
