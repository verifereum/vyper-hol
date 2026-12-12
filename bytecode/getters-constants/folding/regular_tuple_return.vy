X: constant((uint256, uint256)) = (1, 2)
@external
@pure
def f() -> (uint256, uint256):
    return [X][0]
