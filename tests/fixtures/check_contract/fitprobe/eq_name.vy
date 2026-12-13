@external
def f(x: String[5], y: String[100]) -> bool:
    return x == y

@external
def g(x: Bytes[5], y: Bytes[100]) -> bool:
    return y != x
