A: constant(DynArray[uint256, 2]) = empty(DynArray[uint256, 2])
B: constant(DynArray[uint256, 2]) = A

d: DynArray[uint256, 2]

@external
def f():
    self.d = B
