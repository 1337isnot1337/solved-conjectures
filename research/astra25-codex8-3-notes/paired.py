from collections import defaultdict
from itertools import combinations

def con(target, p, q, delta=0, sign=1):
    for a,v in p.items():
        av=sign*v
        for b,w in q.items():
            target[a+b+delta]+=av*w
def trans(A,r,c):
    v=1;B=[[{} for j in range(c)] for i in range(r)]
    for k in range(r-1,-1,-1):
        v=1<<(7*k)
        F=[[defaultdict(int) for j in range(c)] for i in range(r)]
        F[0][0][0]=1
        for i in range(r):
            for j in range(c):
                if i:con(F[i][j],{v:1},F[i-1][j])
                if j:con(F[i][j],{v:1},F[i][j-1])
                if k+1<r:
                    for a in range(i):
                        for b in range(j):
                            con(F[i][j],B[a][b],F[i-1-a][j-1-b],129*v)
        B=F
    return B
def det(F,r,s):
    acc={0:{0:1}}
    for i in range(r):
        res={}
        for t,A in acc.items():
            for j in range(r):
                if (t>>j)&1:continue
                nxt=t | (1<<j)
                con(res.setdefault(nxt,defaultdict(int)),A,F[i][j+s],0,(-1)**((t>>j).bit_count()))
        acc={k:{t:v for t,v in p.items() if v} for k,p in res.items()}
    return next(iter(acc.values()))


if __name__ == "__main__":
    for r in range(2,6):
        S=7-r
        F=trans(0,r,r+S)
        for s in range(S+1):
            p=det(F,r,s)
            t=min(p,key=p.get)
            print(r,s,len(p),p[t],[(t>>(7*i))%128 for i in range(r)],flush=True)
            if p[t]<0:
                print('negative count',sum(1 for v in p.values() if v<0),flush=True)
                break
