error E:
    msg: String[100]

@external
def f(x: String[5]):
    raise E(msg=x)
