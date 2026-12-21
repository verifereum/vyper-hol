B: immutable(DynArray[uint256, 2])

@deploy
def __init__():
    B = [1]

@external
def f() -> DynArray[DynArray[uint256, 2], 3]:
    a: DynArray[DynArray[uint256, 2], 3] = []
    a.append(B)
    return a
