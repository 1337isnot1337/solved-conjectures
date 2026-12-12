"""Create color-star third moments conditional on a common Tutte obstruction."""
from itertools import combinations,combinations_with_replacement,permutations,product
from collections import Counter,defaultdict
from functools import lru_cache
import pickle,time
C=range(6); G=list(permutations(C))
specs=[
 ('I',(0,1),lambda i,j:0 not in (i,j)),
 ('II',(0,),lambda i,j:(i<3)==(j<3)),
 ('III',(0,1,3),lambda i,j:0 in (i,j) or min(i,j)>=3),
 ('IV',(0,2),lambda i,j:min(i,j)<2)]
def recolor(a):
 d={};return tuple(d.setdefault(k,len(d))for k in a)
def pair(h,triple):
 return mk(recolor([h]+[c for t in triple for c in t]))
@lru_cache(None)
def mk(z):
 u=[z[i:i+2]for i in [1,3,5]]
 return min(recolor([z[0],*s,*t,*r])for b in (1,-1)for s,t,r in permutations([p[::b]for p in u]))
def ix(i,j):
 a,b=sorted((i,j));return b*(b-1)//2+a
def unmarked():
 Z=open('O5.dat','rb').read();d=defaultdict(Counter);m=len(Z)//10
 for k in range(m):
  z=Z[10*k:10*k+10]
  for i,j in combinations(range(5),2):
   u=pair(z[ix(i,j)],[(z[ix(x,i)],z[ix(x,j)])for x in range(5)if x not in (i,j)])
   d[u][k]+=1
 return dict(d)
def build():
 maps=defaultdict(list);E=[];PSD=[];region=[];N=0
 for n,H,allow in specs:
  T=[(a,b)for a,b in product(C,repeat=2)if a==b or allow(a,b)]
  R=range(len(T));look={t:i for i,t in enumerate(T)}
  for h in H:
   sym=[tuple(look[p[t[0]],p[t[1]]] for t in (y[::d]for y in T)) for d in [1,-1]for p in G if p[h]==h and all((p[a],p[b]) in look for a,b in T)]
   ip={i:min(p[i]for p in sym)for i in R}
   row=defaultdict(Counter);defs={};joint={};multi={}
   start=N
   for z in combinations_with_replacement(R,3):
    if z in defs:continue
    orb={tuple(sorted(p[i]for i in z))for p in sym}
    K=pair(h,[T[i]for i in z]);maps[K].append(N)
    for r in orb:defs[r]=N
    oo={p for r in orb for p in permutations(r)}
    multi[N]=len(oo)
    for s,t,v in oo:
     joint[s,t,v]=N
     for j,c in enumerate(T[v]):
      row[s,t,j,c][N]+=6
      for u in C:row[s,t,j,u][N]-=1
    N+=1
   # Variables are masses per ordered tuple before normalization by orbit size.
   eq={tuple(sorted((k,y)for k,y in d.items()if y))for d in row.values()};eq.discard(())
   E+=sorted(eq)
   for s in sorted(set(ip.values())):
    PSD.append((n,h,T[s],len(T),[joint[s,t,v]for t,v in product(R,repeat=2)],sum(1 for u in R if ip[u]==s)))
   region.append((n,h,start,N,list(multi.values())))
   print(n,h,len(sym),N-start,len(eq),len(set(ip.values())),flush=True)
 U=unmarked();assert not set(U)-set(maps)
 print('n',N,'eq',len(E),'psd',len(PSD),'maps',len(maps),'actual',len(U),flush=True)
 return dict(maps),E,PSD,region,U
if __name__=='__main__':
 p=time.time()
 data=build()
 pickle.dump(data,open('m3.pkl','wb'))
 print(time.time()-p)

