A: constant(uint256[2]) = [empty(uint256), 1]

@external
def f(x: uint256) -> bool:
    return x in A
