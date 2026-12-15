m: HashMap[Bytes[100], uint256]

@external
def f(x: Bytes[5]) -> uint256:
    self.m[x] = 1
    return self.m[x]
