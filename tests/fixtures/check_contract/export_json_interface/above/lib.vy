from ethereum.ercs import IERC20
from ethereum.ercs import IERC721
import helper
import extra_a
import extra_b
import abi as IJson

implements: IERC20
implements: IJson

totalSupply: public(uint256)
balanceOf: public(HashMap[address, uint256])
allowance: public(HashMap[address, HashMap[address, uint256]])

@external
def transfer(_to: address, _value: uint256) -> bool:
    return True

@external
def transferFrom(_from: address, _to: address, _value: uint256) -> bool:
    return True

@external
def approve(_spender: address, _value: uint256) -> bool:
    return True

@external
@view
def foo() -> uint256:
    return 1
