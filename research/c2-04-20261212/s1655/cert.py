from fan import *
rays=np.loadtxt('rays.txt',int)
def canon(z):return min(tuple(int(z[V.index(tuple(sorted((p[a],p[b]))))]) for a,b in V) for p in [x+y for x in I.permutations([0,1]) for y in I.permutations([2,3,4])])
from collections import Counter
for z,c in sorted(Counter(canon(z) for z in rays).items()):
 a=np.eye(9)
 b=getcost(z)
 g=[a[i]+a[j] for i in range(3) for j in [i+3]]+list(a[6:])
 cst=np.array(z[1:])
 # p >=0, p.e+p.f >= b. Maximize worst margin for relative weights [s*(1-t), s*(1+t)]
 wgt=np.array(list(I.product(*[[(100-k)*r,(100+k)*r] for r in [2,2,2,1,1,1] for k in [15]])))@np.array(g)
 p=linprog([0]*9+[-1],A_ub=np.r_[np.c_[-(a[:,None]+a[None,:]).reshape(-1,9),np.zeros(81)],np.c_[wgt,np.ones(len(wgt))]], b_ub=np.r_[-b.flatten(),wgt@cst],bounds=[(0,None)]*9+[(None,None)])
 u=np.round(p.x[:9]*2,4)
 print(''.join(map(str,z)),(''.join(str(int(v))for v in u) if (u.astype(int)==u).all() else list(u)),round(-p.fun,3),[round(float(v),4) for v in np.array(g)@(p.x[:9]-cst)])
