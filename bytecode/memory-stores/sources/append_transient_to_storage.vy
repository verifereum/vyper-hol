b: transient(DynArray[uint256, 2])
a: DynArray[DynArray[uint256, 2], 3]

@external
def f():
    self.a.append(self.b)
