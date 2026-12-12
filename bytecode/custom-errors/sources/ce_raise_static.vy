error Bad:
    code: uint256
    who: address
    tag: bytes32

@external
def fail(c: uint256, t: bytes32):
    raise Bad(code=c, who=msg.sender, tag=t)
