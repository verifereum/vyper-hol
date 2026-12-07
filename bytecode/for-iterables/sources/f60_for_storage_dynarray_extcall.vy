interface Hook:
    def poke(x: uint256): nonpayable

d: DynArray[uint256, 5]

@external
def set(x: uint256):
    self.d = [x, 2, 3]

@external
def shrink():
    self.d.pop()

@external
def f(h: Hook) -> uint256:
    t: uint256 = 0
    for x: uint256 in self.d:
        extcall h.poke(x)
        t += x
    return t
