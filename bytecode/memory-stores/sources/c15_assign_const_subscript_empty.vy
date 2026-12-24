X: constant(DynArray[DynArray[uint256, 2], 2]) = [[], []]
s: DynArray[uint256, 4]

@external
def f():
    self.s = X[1]
