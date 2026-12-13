interface I:
    def g() -> (Bytes[5], uint256): view

@external
def f(a: address) -> Bytes[100]:
    x: Bytes[100] = b""
    y: uint256 = 0
    x, y = staticcall I(a).g()
    return x
