IMM: immutable(DynArray[String[5], 2])

@deploy
def __init__():
    IMM = ["ab", "cd"]

@external
def f(x: DynArray[String[40], 2] = IMM) -> DynArray[String[40], 2]:
    return x
