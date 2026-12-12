from monot import *
from pathlib import Path
import json,sys,time
def score(n,F,limit):
    A=[(a,b,((c&d)&(x^y)).bit_length()-1) for a,(c,x) in enumerate(F) for b,(d,y) in enumerate(F[:a]) if ((c&d)&(x^y)).bit_count()==1]
    P={(i,v):d for d,(i,v) in enumerate((i,v) for i,(e,b) in enumerate(F) for v in range(n) if e>>v&1)}
    m=len(P)
    M=np.zeros((len(A)+len(F)+2*m,m+1))
    b=np.zeros(M.shape[0]);b[:len(F)]=-1
    for (i,v),j in P.items():
        M[i,j]=-1;M[-2*j-1,j]=1;M[-2*j-2,j]=-1
    M[-2*m:,-1]=-1
    for k,(i,j,v) in enumerate(A):M[k+len(F),P[i,v]]=M[k+len(F),P[j,v]]=1
    obj=np.zeros(m+1);obj[-1]=1
    z=linprog(obj,A_ub=M,b_ub=b,bounds=(None,None),method='highs',options={'threads':1})
    if not z.success or z.fun>limit+1e-6:return
    return z.fun,[(int(a!=0),''.join(str(v) for v in range(n) if e>>v&1),{str(v):round(z.x[P[i,v]],5) for v in range(n) if e>>v&1}) for i,(e,a) in enumerate(F)]
def go(n,nit,limit):
    gen=sat(n)
    best=limit
    count=0
    for it in range(nit):
        F=next(gen)
        if any(e.bit_count()==1 for e,a in F):continue
        count+=1
        z=score(n,F,best)
        if z and z[0]+1e-6<best:
            best,D=z
            print(n,it,len(F),best,flush=True)
            Path(f'best-{n}-{best:.3f}').write_text(json.dumps(D))
            if best<=2:break
    print('done',n,count,best,flush=True)
if __name__=='__main__':
 D=json.load(open('w5'));print('base score',score(5,[(sum(1<<int(i) for i in t),s*sum(1<<int(i) for i in t)) for s,t,m in D],999)[0],flush=True)
 for n in [5,6,7,8]:go(n,int(sys.argv[1]),90)
