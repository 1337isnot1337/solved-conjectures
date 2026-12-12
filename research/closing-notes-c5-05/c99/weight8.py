from math import comb
import numpy as np
from scipy.optimize import linprog
def K(n,j,s):
    return sum((-1)**i*comb(s,i)*comb(n-s,j-i) for i in range(j+1))
n=99
def cert(w=list(range(36,61,2)),pr=False):
    js=range(9)
    P=np.array([[K(n,j,s) for s in [0]+w] for j in js],dtype=int)
    rec=[]
    for z in range(20):
        tmax=min(z*(z-1)//6, (3*z+z*z//9)//6)
        bmin={1:z, 2:comb(z,2)+7*z-3*tmax,3:231-7*z+comb(z,3)+z*(7*z-3*tmax),4:2079+AA, 5:23868+12*AA,6:24486}
        TT=P-np.array([bmin.get(j,0) for j in js])[:,None]; TT=np.vstack((TT,-TT[1]))
        TT=np.vstack((TT,2*TT[4]-267*P[2]-91*P[1],P[4]-47*P[2]-7*P[1],P[3]-231*P[0]-12*P[2]))
        TT=np.vstack((TT,TT[10]-18*TT[12]))
        u=np.maximum(abs(TT[:,1:]).max(axis=1),1.)
        r=linprog(-np.ones(len(w)),-TT[:,1:]/u[:,None],TT[:,0]/u,method='highs')
        if r.success:
            rec.append([1-r.fun,z,[str(s)+"/"+str(round(x)) for s,x in zip(w,r.x) if x>0.001],[(j,round(float(-v/u[j]),8)) for j,v in enumerate(r.ineqlin.marginals) if v<0]])
    print(w,len(rec));print(*sorted(rec,reverse=True)[:1],sep='\n')
for a in [0,333,500,700,900,1000,1500]:
    AA=a
    cert(list(range(36,61,4)))
