interface Hook:
    def poke(x: uint256): nonpayable

a: uint256[3]

@external
def f(h: Hook) -> uint256:
    t: uint256 = 0
    for x: uint256 in self.a:
        extcall h.poke(x)
        t += x
    return t
