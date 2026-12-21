B: immutable(DynArray[uint256, 2])

@deploy
def __init__():
    B = [1]
a: DynArray[DynArray[uint256, 2], 3]

@external
def f():
    self.a.append(B)
