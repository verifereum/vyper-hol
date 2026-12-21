b: transient(DynArray[uint256, 2])

@external
def f() -> DynArray[DynArray[uint256, 2], 3]:
    a: DynArray[DynArray[uint256, 2], 3] = []
    a.append(self.b)
    return a
