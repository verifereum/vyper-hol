import lib

initializes: lib

d: DynArray[uint256, 5]
t: public(uint256)

@deploy
def __init__():
    self.d = [1, 2]
    for x: uint256 in self.d:
        lib.__init__()
        self.t += x
