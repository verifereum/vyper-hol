entries: HashMap[uint256, Bytes[5]]

@external
@view
def f(key: uint256) -> Bytes[65]:
    return self.entries[key]
