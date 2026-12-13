X: constant(DynArray[String[5], 2]) = ["ab", "cd"]

@external
def f(x: DynArray[String[40], 2] = X) -> DynArray[String[40], 2]:
    return x
