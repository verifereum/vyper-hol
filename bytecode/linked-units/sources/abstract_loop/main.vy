import lib_abs

initializes: lib_abs

@override(lib_abs)
def hook(x: uint256):
    pass

@external
def f() -> uint256:
    return lib_abs.total()
