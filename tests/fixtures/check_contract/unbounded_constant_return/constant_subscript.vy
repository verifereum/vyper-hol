WORDS: constant(DynArray[String[8], 2]) = ["cat", "dog"]

@external
@pure
def read() -> String[INF]:
    return WORDS[0]
