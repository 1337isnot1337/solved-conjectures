from hess import *
from stress import calc
from samples import matrices
from itertools import combinations
def top(d,w=False,printv=False,K=4):
    s=np.r_[1-2.**(-np.arange(0,d+1)),1]
    h=np.diff(s)
    x,y=qdata(s,2*K+2,20)
    for i,j,F,Fw,O,Ow in calc(x,y,K):
        if i%2 or j%2:continue
        for M,a in [(Fw,'F'),(Ow,'O')]:
            e,V=la.eigh(M/np.outer(h,h))
            if e[-1]<1e-6:continue
            v=V[:,-1]/h
            v=(v-v[0])/(v[-1]-v[0])
            print(i,j,a,d,e[-1], np.round(v,8)if printv and i<j else '')
            if not w or i==j:continue
            best=(0,)
            for z in 2.**(-np.arange(13)):
                q=0.125*z*v
                seq=list(zip((s[:-1]/s[1:])[::-1],2*np.arctan(q[::-1])))
                U,c,A,B,D,X=matrices(seq,5)
                f=la.norm(D[:2,:4])**2*A[1]*A[3]/64
                if f-1>best[0]:best=(f-1,q)
            print('best',best)
if __name__=='__main__':
    for d in [6,8,9,10,11,13,17,22]:
        top(d,True,True,8)
    top(32,K=12)
