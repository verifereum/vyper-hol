a: transient(DynArray[uint256, 4])

@external
def f(x: uint256, to: address) -> uint256:
    self.a = [x, 3]
    s: uint256 = 0
    for v: uint256 in self.a:
        raw_call(to, b"", is_static_call=False)
        s += v
    return s
