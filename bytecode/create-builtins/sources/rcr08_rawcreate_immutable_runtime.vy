initcode: immutable(Bytes[64])

@deploy
def __init__():
    self.initcode = b"\x7f0123456789abcdef0123456789abcdef"

@external
def deploy() -> address:
    return raw_create(self.initcode)
