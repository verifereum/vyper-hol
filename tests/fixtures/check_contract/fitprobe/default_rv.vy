interface I:
    def g() -> Bytes[100]: view

@external
def f(a: address, x: Bytes[5]) -> Bytes[100]:
    return staticcall I(a).g(default_return_value=x)
