from itertools import combinations_with_replacement
from sys import argv

def test(H,b,total=1200):
    n=len(b)
    c=[[H-sum(b[i:j+1]) for i in range(j+1)] for j in range(n)]
    t=sorted(set(z for e in c for z in e if z<H))
    blocks=[]
    for a in range(1,n+1):
        for z in range(a):
            for p in combinations_with_replacement(t,a-z):
                if sum(p)<total:
                    blocks.append((a,(-1,)*z+p,sum(p)))
    def order(bs):
        bs=bs[:]
        z=n-sum(a for a,_,_ in bs)
        if z:bs.append((z,(-1,)*z,0))
        pref=[[0] for _ in bs]
        def go(j):
            if j==n:return True
            for k,(a,v,_) in enumerate(bs):
                if len(pref[k])>a:continue
                if k and bs[k]==bs[k-1] and len(pref[k])==len(pref[k-1])==1: continue
                if all(v[s]<c[j][i] for s,i in enumerate(pref[k])):
                    pref[k].append(j+1)
                    if go(j+1):return True
                    pref[k].pop()
            return False
        return go(0)
    def search(a,m,start,bs):
        if bs and not order(bs): return bs
        for i in range(start,len(blocks)):
            z=blocks[i]
            if a<z[0]:break
            if m<=z[2]:continue
            r=search(a-z[0],m-z[2],i,bs+[z])
            if r:return r
    return search(n,total,0,[])
if __name__=='__main__':
    for d in map(int,argv[1:]):
        v=[0,0,d,100,d,d,0,0]
        print(d,v,test(400+d,v),flush=True)
