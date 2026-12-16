SEED: constant(Bytes[1]) = b"a"

@internal
@pure
def first(_digest: bytes32) -> uint256:
    return 0

@internal
@pure
def overlap() -> uint256:
    xs: DynArray[DynArray[uint256, 2], 2] = [[3], [0]]
    xs[0][xs.pop()[0]] = 42
    return xs[0][0]

@external
@pure
def run() -> uint256:
    xs: DynArray[uint256[2], 2] = [[3, 4], [8, 9]]
    xs[0][self.first(sha256(SEED))] = 42
    return xs[0][0]

@external
@pure
def call_overlap() -> uint256:
    return self.overlap()
