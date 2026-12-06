interface Oracle:
    def look(x: uint256) -> uint256: view

d: DynArray[uint256, 5]

@external
def set(x: uint256):
    self.d = [x, 2]

@external
def f(o: Oracle, to: address) -> uint256:
    t: uint256 = 0
    for x: uint256 in self.d:
        t += staticcall o.look(x)
        raw_call(to, b"", max_outsize=0, is_static_call=True)
    return t
