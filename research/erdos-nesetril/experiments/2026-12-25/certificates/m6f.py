from collections import Counter
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import numpy as np
import sys
def solve(n,d=6,cut=11,k=49):
    keys=[]; columns=[]; urhs={}; erhs={}
    def var(name):
        keys.append(name); col=Counter();columns.append(col);return col
    def equal(label,val=0): erhs[label]=val
    def upper(label,val=0): urhs[label]=val
    R=range(1,d+1)
    for r in R:equal(('count',r))
    for r in R:
        for s in range(r,d+1):equal(('pair',r,s))
    upper('loss')
    upper('peng',1.)
    for r in R:
        u=var(('v',r));u['count',r]=1
        for key in ['d','s','b','k','mass','e']:
            equal((key,r))
        for key in ['blue','a','miss','cost','tri']:
            upper((key,r))
        for i in range((r+1)//2):
            upper(('lift',r,i))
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
        upper(('wedge',r))
        for s in R:
            u=var(('z',r,s));u['wedge',r]=1
            for h in range(1,s):
                upper(('zcap',r,s,h));u['zcap',r,s,h]=-1
                columns[keys.index(('v',s))]['zcap',r,s,h]=-h*(h+1)//2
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
            u=var(('p',r,s,j,a,b,z));u['pair',r,s]=1
            if r==s:u['wedge',r]-=z
            for R1,S,A,B in [(r,s,a,b),(s,r,b,a)]:
                if red:
                    for h in range(1,S):u['zcap',R1,S,h]+=h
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
    from scipy.sparse import hstack,eye
    def hist(v,rem,i):
        if i==1:
            yield (rem,)+v
        else:
            for h in range(rem//i+1):yield from hist((h,)+v,rem-h*i,i-1)
    H=np.array(list(hist((),2*n,d)))
    if '-bad' in sys.argv:H=np.array([[6,2,0,3,4,4]])
    M=H.sum(axis=1)
    H=H[(M*(M-1)>=2*n)]
    print('n',n,len(H),flush=True)
    rhs=np.column_stack([*H.T]+[H[:,r]*(H[:,s]-int(r==s))//(1+int(r==s)) for r in range(d) for s in range(r,d)])
    U,u=mat(urhs);E,e=mat(erhs)
    cols=rhs.shape[1]
    # Extend model with one cheap feasible artificial column per row.
    from scipy.sparse import vstack
    A=vstack([U,E,-E]).tocsr()
    b=np.hstack([u,e,-e])
    A=hstack([A,-eye(A.shape[0])]).tocsr()
    c=np.hstack([c,np.ones(A.shape[0])*.05])
    limit=61/30
    pp=rhs.shape[0]
    worst=0; counts=0;fails=0;idx=0
    scores=np.full(len(rhs),100.)
    while True:
        idx=np.argmax(scores)
        if scores[idx]<limit-1e-7:break
        e[:cols]=rhs[idx]
        b=np.hstack([u,e,-e])
        opt=linprog(c,A,b,method='highs',options={'threads':1})
        if not opt.success:raise RuntimeError(opt.message)
        L=opt.ineqlin.marginals
        bound=-(u@L[:len(u)]+rhs@(L[len(u):len(u)+cols]-L[len(u)+len(e):len(u)+len(e)+cols]))
        assert abs(bound[idx]+opt.fun)<1e-5
        scores=np.minimum(scores,bound)
        counts+=1
        if -opt.fun>worst:
            worst=-opt.fun;worsth=H[idx];worstx=opt.x
        if -opt.fun>=limit-1e-7:
            print('issue',H[idx],-opt.fun,np.sum(opt.x[len(keys):]),flush=True)
            scores[idx]=-100.;fails+=1
            if fails>=3:break
        if counts%100==0: print(counts, (scores>limit).sum(),flush=True)
    print('done',n,counts,'bad',fails,'peak',worst,worsth,flush=True)
    if '-v' in sys.argv:
        for name,value in zip(keys,worstx):
            if value>1e-5:print(name,round(value,4))
for n in ([int(s) for s in sys.argv[1:] if s.isdigit()] or range(26,34)):
    solve(n)
