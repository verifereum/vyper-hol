A: constant(DynArray[uint256, 2]) = [1]

@external
def f(x: DynArray[uint256, 4] = A) -> uint256:
    return len(x)
