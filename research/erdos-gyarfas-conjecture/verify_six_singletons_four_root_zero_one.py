from itertools import combinations
from collections import Counter
def adjof(edges):
    adj={}
    for a,b in edges:
        if b in adj.get(a,()):return None
        adj.setdefault(a,set()).add(b);adj.setdefault(b,set()).add(a)
    return adj
def witness(adj):
    def go(v,p):
        for w in sorted(adj[v]):
            if w==p[0] and len(p) in (4,8,16):return p
            if w>p[0] and w not in p and len(p)<16:
                q=go(w,p+[w])
                if q:return q
    for a in sorted(adj):
        p=go(a,[a])
        if p:return p
    return None

I=[('A','u'),('u','M'),('M','w'),('w','B')]
F=I+[('A','v'),('B','v'),('v','T')]
S=F+[('M','h'),('T','h'),('h','J')]
X=[('L','C'),('C','R'),('L','E'),('E','F'),('F','S'),('R','S'),('S','Z')]
X2=X+[('L','g'),('Z','g'),('g','k')]
ys=[(I,'AABBM','M'),(F,'ABMTT','AB'),(S,'ABJJT','T')]
xs=[(X,'LRZZ','R'),(X2,'RZkk','Z'),([('a','c'),('b','c')],'aabb','a')]
def pairs(ed1,ps1,s1,ed2,ps2,s2,k=3):
    e0=[('Y'+a,'Y'+b) for a,b in ed1]+[('X'+a,'X'+b) for a,b in ed2]
    cand=set()
    for ps in combinations(ps1,k):
        for qs in combinations(ps2,k):
            for qt in set(permutations(qs)):
                tt=tuple(sorted(zip(ps,qt)))
                if len(set((a in s1)^(b in s2) for a,b in tt))>1:continue
                if tt in cand: continue
                cand.add(tt)
                g=adjof(e0+[('Y'+a,'X'+b) for a,b in tt])
                if g and not witness(g):yield (tt,e0+[('Y'+a,'X'+b) for a,b in tt])

from itertools import permutations,product
from functools import lru_cache
from itertools import product
names=('A','B','C','D')
def role(ps,sg,site):
 L=[a in sg for a in ps]
 return 'C' if len(set(L))==1 else 'S' if L.count(site in sg)==1 else 'D'
@lru_cache(None)
def seam_cached(a,b,k):
 return tuple(t for t,_ in pairs(*a,*b,k))
def seam(a,b,k):
 g=lambda z:(tuple(z[0]),z[1],frozenset(z[2]))
 return seam_cached(g(a),g(b),k)
R=([('a','q'),('q','b')],'aabb','a')
P=tuple((i,j) for i,j in product(range(2),range(2,4)))
CSS=((0,2,3),(1,3,2)),((0,2,2),(0,3,2),(1,2,2))
# Four-root cubic planar neighborhood replay
from itertools import combinations,permutations,product
import sys
from collections import Counter

from subprocess import check_output,run
from pathlib import Path
from tempfile import TemporaryDirectory
import sys
def fan(ms,cs,tags,reps,ps,center,SW):
    n=len(ps[center])
    D=[{x:i for i,x in enumerate(sorted({x for edge in g[0] for x in edge}))} for g in ms]
    left=[list(p) for p in ps]
    for (u,v,k),(x,y) in zip(cs,reps):
        left[u].remove(x);left[v].remove(y)
    T=12-2*len(cs);U=sum(SW)
    data=[center,n,(U-T)//2]
    for j,M in enumerate(ms):data += [sum(1<<D[j][x] for x in M[2]),len(ps[j]),sum(x in M[2] for x in ps[j]),SW[j],len(left[j]),*[D[j][x] for x in left[j]]]
    data+=[len(cs)]
    for (u,v,k),(x,y) in zip(cs,reps):data += [u,v,D[u][x],D[v][y]]
    ed=[(16*j+D[j][a],16*j+D[j][b]) for j,g in enumerate(ms) for a,b in g[0]]
    ed += [(16*u+D[u][x],16*v+D[v][y]) for (u,v,k),H in zip(cs,tags) for x,y in H]
    data+=[len(ed)]
    for a,b in ed:data += [a,b]
    val=check_output([NATIVE],input=" ".join(map(str,data)),text=True).strip()
    assert val in ('0','1')
    if val=='1':yield True


def check(mode,row):
    checks=Counter(); ordinal=0
    for i,A in enumerate(ys):
     if i!=row:continue
     for j,C in enumerate(ys):
        if mode in (0,3,4) and j<i:continue
        ms=(A,R,C,R)
        for cs0 in [()] if mode==4 else [(P[mode],)]:
         cs=tuple((*c,2) for c in cs0)
         if len({a for ab in cs0 for a in ab})==3 and Counter(a for ab in cs0 for a in ab).get(1,0)==2:continue
         if Counter(a for ab in cs0 for a in ab).get(3,0)==2:continue
         for tags in product(*(seam(ms[a],ms[b],k) for a,b,k in cs)):
           slots=[list(m[1]) for m in ms]
           et=[(names[f]+a,names[f]+b) for f,g in enumerate(ms) for a,b in g[0]]
           used=[[],[],[],[]]
           for (a,b,k),T in zip(cs,tags):
            for x,y in T:
             used[a].append(x);used[b].append(y)
             et.append((names[a]+x,names[b]+y))
           if any(Counter(p)-Counter(z) for p,z in zip(used,slots)):continue
           G=adjof(et)
           if not G or witness(G):continue
           for f,U in enumerate(used):
            for z in U:slots[f].remove(z)
           ordinal+=1
           checks["signature"]+=1
           failed=[]
           def score(reps):
            pp=[p[:] for p in slots]
            singleton=0
            for (a,b,k),(x,y) in zip(cs,reps):
              pp[a].append(x);pp[b].append(y)
            for (a,b,k),(x,y) in zip(cs,reps):
              singleton+=(role(pp[a],ms[a][2],x)=='S')+(role(pp[b],ms[b][2],y)=='S')
            return sum(2*min(sum(x in M[2] for x in P),sum(x not in M[2] for x in P)) for M,P in zip(ms,pp)),-singleton
           for reps in sorted(product(*tags),key=score):
            ps=[p[:] for p in slots]
            for (a,b,k),(x,y) in zip(cs,reps):
               ps[a].append(x);ps[b].append(y)
            opts=[]
            for M,ports0 in zip(ms,ps):
               ss={sum((p in M[2])!=(q in M[2]) for p,q in zip(order,order[1:]+order[:1])) for order in set(permutations(ports0))}
               opts.append(sorted(ss))
            joint=tuple(z for z in product(*opts) if sum(z)>=12-2*len(cs))
            hits=[]
            for SW in joint:
               if all(next(fan(ms,cs,tags,reps,ps,center,SW),None) is not None for center in sorted(range(4),key=lambda r:len(ps[r]))):
                  hits.append(SW)
            if not hits:
               failed.append(True)
               break
            v=hits
           if failed:checks["excluded"]+=1
           else:
               checks["unresolved"]+=1
               print("survivor",i,j,tags,v,flush=True)
    expected={0:(36,21,2),1:(18,18,6),3:(6,4,2),4:(3,2,1)}[mode][row]
    assert checks=={"signature":expected,"excluded":expected},(mode,row,checks)
    print(mode,row,checks,flush=True)

if __name__=="__main__":
    modes=tuple(map(int,sys.argv[1:])) if len(sys.argv)>1 else (0,1,3,4)
    assert all(m in (0,1,3,4) for m in modes),modes
    with TemporaryDirectory() as tmp:
        NATIVE=str(Path(tmp)/"four_root_fan")
        run(["g++","-O3","-std=c++17","-o",NATIVE,str(Path(__file__).with_name("four_root_exact_switch_fan.cpp"))],check=True)
        for m in modes:
            for i in range(3):check(m,i)
