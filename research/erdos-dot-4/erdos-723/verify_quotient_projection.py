"""Exact checks of the omitted-direction identity and sharp carry example."""
import numpy as np

def marg(F,labels,p):
    return np.array([np.sum(F[labels==j]) for j in range(p)],dtype=np.int64)

rng=np.random.default_rng(723)
for p in [3,5,7,11,13,17,19,23,29,31,37,41]:
    x,y=np.indices((p,p));z=(x+y)%p
    remaining=[(x+d*y)%p for d in range(2,p)]
    F=(x+y)//p;q=(p-1)//2
    ms=[marg(F,j,p) for j in [x,y,z]]
    assert np.array_equal(p*F,ms[0][x]+ms[1][y]+ms[2][z]-2*q)
    assert all(np.array_equal(np.sort(r),np.arange(p)) for r in ms)
    assert all(np.all(marg(F,j,p)==q) for j in remaining)
    # Test two omitted directions with x,y as their labels.
    for _ in range(20):
        A,B=rng.integers(0,5,(2,p))
        G=A[x]+B[y];s=A.sum()+B.sum()
        assert np.array_equal(p*G,marg(G,x,p)[x]+marg(G,y,p)[y]-s)
        assert all(np.all(marg(G,(x+d*y)%p,p)==s) for d in range(1,p))
print('12 exact carry witnesses and 240 two-direction projection checks.')
