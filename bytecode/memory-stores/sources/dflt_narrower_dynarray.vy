IMM: immutable(DynArray[String[5], 2])

@deploy
def __init__():
    self.IMM = ["ab", "cd"]

@external
def f(x: DynArray[String[40], 3] = self.IMM) -> DynArray[String[40], 3]:
    return x
