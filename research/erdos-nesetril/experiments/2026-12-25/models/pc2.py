import ast
from preselect import *
from motif import motifs
def pair(x,y):return (min(x,y),max(x,y))
def loss(a,x,y):
 S=(a[x]|a[y])&~((1<<x)|(1<<y))
 return 5*(a[x]&a[y]).bit_count()+sum((S&a[z]).bit_count() for z in bits(S))//2
def attach(a,x,y):
 if a[x]>>y&1:return True
 if x==y or a[x].bit_count()==5 or a[y].bit_count()==5:return False
 a[x]|=1<<y;a[y]|=1<<x;return True

def matches(a,z,pattern,cands=0):
 # For fully exposed N(z) and partial outer signatures, see if can realize profile
 pass
def possibles(a,r,z):
 if triangle(a,z):return False
 size=len(a)
 k=5-a[z].bit_count()
 if k==0 and all(pair(z,y)in r or triangle(a,y)for y in bits(a[z])):return False
 existing=[x for x in range(size)if x!=z and a[x].bit_count()<5 and not(a[z]>>x&1)and not(a[z]&a[x])]
 for i in range(min(k,len(existing))+1):
  for opt in itertools.combinations(existing,i):
   b=a+[0]*(k-i+5)
   for t in (*opt,*range(size,size+k-i)):attach(b,z,t)
   if triangle(b,z) or any(loss(b,z,y)>9 for y in bits(b[z])):continue
   if sum(3/(17+3*loss(b,x,y)) for x,y in r)<1.99999999:continue
   N=bits(b[z])
   for X in itertools.permutations(N):
    y=X[0]
    if pair(z,y)in r or triangle(b,y):continue
    for w,P,mark,L in motifs:
     if any(not triangle(b,X[j])and b[X[j]].bit_count()==5 and sum(b[h].bit_count()<5 for h in bits(b[X[j]]))<2 for j in bits(mark)):continue
     # target triple first, then potential fourth
     masks=[sum(1<<X[l]for l in bits(p))for p in P]
     avail=[q for q in range(size)if q!=z and q not in N]+list(range(size+k-i,len(b)))
     def fill(c,d,used):
      if d==len(P):
       if any(loss(c,z,v)>9 for v in N):return False
       if sum(3/(17+3*loss(c,x,y)) for x,y in r)<1.99999999:return False
       C=[sum(m.bit_count()-1 for m in P if m>>t&1)for t in range(5)]
       W=w
       for j,t in enumerate(X):
        cost=max(L[j]+sum((c[t]&c[h]).bit_count()-1 for h in N if h!=t)-C[j],loss(c,z,t),L[j])
        W-=3/(17+3*L[j])-3/(17+3*cost)
       if W<2.049999:return False
       if any(not triangle(c,X[j]) and c[X[j]].bit_count()==5 and sum(c[h].bit_count()<5 for h in bits(c[X[j]]))<2 for j in bits(mark)):return False
       print('f=',(z,y),'P=',P,'X=',X,'Δ',[(j,h)for j in range(len(c))for h in bits(c[j])if j<h and (j>=size or not(a[j]>>h&1))], 'Lm', [loss(c,z,u)for u in X])
       return True
      mask=masks[d];new=False
      for q in avail:
       if q in used or (mask|c[q]).bit_count()>5:continue
       if q>=size:
        if new:continue
        new=True
       e=c.copy()
       if not all(attach(e,q,u) for u in bits(mask)):continue
       if triangle(e,y)or triangle(e,z):continue
       if fill(e,d+1,used|{q}):return True
      return False
     if fill(b,0,set()):return True
 return False

for line,(w,a,r,d) in zip(open('pci0'),sorted(calc(),key=lambda t:-t[0])):
 if 'hit' in line:continue
 if w<2.03:break
 C=ast.literal_eval(line.split(' ',1)[1])[1]
 R={pair(x,y):l for (x,y),l in r.items()}
 print(w,C,flush=True)
 for x in C:print(x,possibles(a,R,x),flush=True)
