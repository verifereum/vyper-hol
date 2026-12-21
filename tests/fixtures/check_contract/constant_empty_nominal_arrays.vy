struct S:
    x: uint256

flag F:
    A
    B

VALUE: constant((DynArray[S, 2], DynArray[DynArray[F, 2], 2])) = ([], [[]])

@external
@pure
def f() -> (DynArray[S, 4], DynArray[DynArray[F, 4], 3]):
    return VALUE
