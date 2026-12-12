from itertools import product, permutations, combinations
from functools import lru_cache
from time import time
from collections import Counter,defaultdict
C=range(6)
def rec(pre=(),high=0,lim=10):
 if len(pre)==lim:
  yield pre
  return
 for a in range(min(6,high+1)):
  yield from rec(pre+(a,),max(high,a+1),lim)
def ix(i,j):
 a,b=sorted((i,j));return b*(b+1)//2+a
def mv(p):
 return tuple(ix(p[i],p[j]) for j in range(len(p))for i in range(j+1))
m4=[mv(p)for p in permutations(range(4))]
def recolor(a):
 b={};return tuple(b.setdefault(j,len(b))for j in a)
def orbit(q):return {recolor(q[i]for i in m)for m in m4}
def valid(q):
 for i,j in combinations(range(4),2):
  a={q[ix(i,j)]}
  if q[ix(i,i)]==q[ix(j,j)] and q[ix(i,i)] in a:continue
  for k in range(4):
   if k not in (i,j):a.update([q[ix(i,k)],q[ix(j,k)]])
  if len(a)==5 and (q[ix(i,i)]not in a or q[ix(j,j)]not in a):return False
 return True
def gen():
 seen=set();roots=[]
 for z in rec():
  if z in seen:continue
  seen.update(orbit(z))
  if valid(z):roots.append(z)
 print('labeled orbits',len(seen),'root reps',len(roots),flush=True)
 return roots
@lru_cache(None)
def key(z):
 return [min(recolor([z[i] for i in m]+[a])for m in [mv((0,1,2)),mv((0,2,1))])for a in C]
def build(Z):
 Y=defaultdict(Counter)
 leaf=[((i,*a),j,ix(i,j))for i,j in permutations(range(4),2)for a in [tuple(r for r in range(4)if r!=i and r!=j)]]
 for k,z in enumerate(Z):
  for p,j,r in leaf:
   q=key(tuple(z[i]for i in mv(p)))
   Y[q[z[r]]][k]+=6
   for m in q:Y[m][k]-=1
 return Y
if __name__=='__main__':
 import pickle
 start=time();Z=gen();Y=build(Z);pickle.dump((Z,Y),open('looptbl','wb'));print(len(Y),time()-start,flush=True)

