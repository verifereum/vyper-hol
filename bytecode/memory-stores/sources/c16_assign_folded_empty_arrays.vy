struct S:
    value: uint256

flag F:
    A
    B

SN: constant(DynArray[DynArray[S, 2], 2]) = [[]]
FN: constant(DynArray[DynArray[F, 2], 2]) = [[]]
UN: constant(DynArray[DynArray[uint256, 2], 2]) = [[]]
SE: constant(DynArray[S, 2]) = []
FE: constant(DynArray[F, 2]) = []
UE: constant(DynArray[uint256, 2]) = []

s: DynArray[S, 4]
f: DynArray[F, 4]
u: DynArray[uint256, 4]

@external
def from_subscript():
    self.s = SN[0]
    self.f = FN[0]
    self.u = UN[0]

@external
def from_conditional():
    self.s = SE if True else SE
    self.f = FE if True else FE
    self.u = UE if True else UE

@external
def from_initializer():
    a: DynArray[S, 4] = SN[0]
    b: DynArray[F, 4] = FE if True else FE
    c: DynArray[uint256, 4] = UN[0]
    self.s = a
    self.f = b
    self.u = c
