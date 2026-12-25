from collections import Counter
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
import sys
def solve(n,m,h,d=6,cut=11,k=49):
    keys=[]; columns=[]; urhs={}; erhs={}
    def var(name):
        keys.append(name); col=Counter();columns.append(col);return col
    def equal(label,val=0): erhs[label]=val
    def upper(label,val=0): urhs[label]=val
    R=range(1,d+1)
    equal('n',2*n)
    equal('one',h)
    upper('loss')
    upper('peng',1.)
    for r in R:
        u=var(('v',r));u['n']=r;u['one']=int(r==1)
        equal(('onepair',r));u['onepair',r]=int(r==1)-h
        for key in ['d','s','b','k','mass','e']:
            equal((key,r))
        for key in ['blue','a','miss','cost','tri']:
            upper((key,r))
        for i in range((r+1)//2):
            upper(('lift',r,i))
        equal(('m',r))
        u['m',r]=1-m
        u['d',r]=-r;u['blue',r]=r-d;u['s',r]=r-2*n
        u['a',r]=-(d-1)*r;u['b',r]=r;u['k',r]=r
        u['mass',r]=-r
        u['e',r]=-2*n
        u['loss']=-r*r-(n-1)*r/2
        u['miss',r]=-(d-1)*d
        for l in range(cut+1):
            u=var(('w',r,l))
            u['mass',r]=1;u['cost',r]=-l;u['loss']=-l/2
            u['peng']=.5/(d*d/2+2*d-1+l)
            u['obj']=-.5/((3*k//2)-1/3-2*d*(d-1)+l)
    for r in R:
      for s in range(r,d+1):
       for j in (0,1,2):
        red=int(j==2); adj=int(j>0)
        for a in range(r+1-red):
         for b in range(s+1-red):
          if r==s and b<a:continue
          p=r-red-a;t=s-red-b
          if not adj and p*t and (max(p,t)>=d or max((p-1)*t,(t-1)*p)>cut): continue
          for z in range(min(a,b)+1):
            c=a+b-z
            if c+max(p,t)+adj>d:continue
            if red and c*d>cut:continue
            if adj and max(a,b)>0 and c-1+d>cut:continue
            if not adj and c==0 and p*t==0:continue
            u=var(('p',r,s,j,a,b,z))
            for R1,S,A,B in [(r,s,a,b),(s,r,b,a)]:
                u['m',R1]+=1;u['onepair',R1]+=int(S==1)
                u['d',R1]+=red;u['blue',R1]+=adj-red
                u['s',R1]+=S
                u['a',R1]+=A;u['b',R1]+=B-adj*S;u['k',R1]+=z-red*S
                u['miss',R1]+=c
                u['cost',R1]+=A*(c-1)+d*adj*A
                u['loss']+=adj*R1*S
                u['e',R1]+=S-B if not adj else 2*S-B
                if not adj:
                    for i in range((R1+1)//2):
                        u['lift',R1,i]+=(S-B)*(int(A<=i)-int(A>=R1-i))
    def mat(D):
        inds={k:i for i,k in enumerate(D)}
        I=[];J=[];V=[]
        for j,col in enumerate(columns):
            for k,v in col.items():
                if k in inds and v:
                    I.append(inds[k]);J.append(j);V.append(v)
        return coo_matrix((V,(I,J)),shape=(len(D),len(columns))).tocsr(),np.array(list(D.values()))
    c=np.array([col['obj'] for col in columns])
    opt=linprog(c,*mat(urhs),*mat(erhs),method='highs',options={'threads':1})
    if not opt.success:return
    print(n,m,h,-opt.fun, flush=True)
    if opt.success and '-v' in sys.argv:
        for name,value in zip(keys,opt.x):
            if value>1e-5:print(name,round(value,4))
        if '-dual' in sys.argv:
            for D,L in [(urhs,opt.ineqlin),(erhs,opt.eqlin)]:
                for key,mu in zip(D,L.marginals):
                    if abs(mu)>1e-7: print(key,round(mu,8))
for n in ([int(s) for s in sys.argv[1:] if s.isdigit()] or range(26,34)):
    for m in ([int(s) for s in sys.argv[1:] if s.startswith('+')] or range((2*n+5)//6,n+15)):
        for h in range(max(0,2*m-2*n),(d0:=6*m-2*n)//5+1):solve(n,m,h)
