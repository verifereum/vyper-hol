d: DynArray[uint256, 5]

@internal
def _pay(to: address, x: uint256):
    send(to, x)

@external
def set(x: uint256):
    self.d = [x, 2]

@external
def f(to: address) -> uint256:
    t: uint256 = 0
    for x: uint256 in self.d:
        self._pay(to, x)
        t += x
    return t
