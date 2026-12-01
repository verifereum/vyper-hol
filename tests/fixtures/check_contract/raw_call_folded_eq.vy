# Pinned Vyper 577d2534: raw_call inside a folded comparison, in both target
# forms (original calldata and ordinary bytes).
target: address

@external
def forward():
    assert 123 == abi_decode(raw_call(self.target, msg.data, max_outsize=32), uint256)

@external
def empty_result():
    assert raw_call(msg.sender, b'', max_outsize=1, gas=10, value=1000*1000) == b''
