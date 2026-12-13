IMM: immutable(String[5])

@deploy
def __init__():
    IMM = "hello"

@external
def f(x: String[100] = IMM) -> String[100]:
    return x
