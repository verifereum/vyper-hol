import errors as Errors
import helper

@external
def run(mode: uint256):
    assert mode != 0, Errors.Unavailable()
    if mode == 1:
        raise Errors.Invalid(mode=mode, account=msg.sender)
    raise helper.Errors.Invalid(mode=mode, account=msg.sender)
