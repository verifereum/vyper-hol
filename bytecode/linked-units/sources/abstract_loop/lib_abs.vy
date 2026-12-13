d: DynArray[uint256, 5]

@abstract
def hook(x: uint256): ...

def total() -> uint256:
    t: uint256 = 0
    for x: uint256 in self.d:
        self.hook(x)
        t += x
    return t
