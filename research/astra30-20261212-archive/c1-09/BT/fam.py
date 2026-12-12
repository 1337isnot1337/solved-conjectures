import itertools as it,collections as co
C=range(6); U=set(C)
P=list(it.combinations(C,3)); Q=[sum(1<<i for i in t) for t in P]
masks={t:sum(1<<i for i in t)for t in P}
def perm(v,p):return sum(1<<p[i] for i in C if v>>i&1)
perms=list(it.permutations(C))
def orbits():
 seen=set()
 for a in it.product([0,1],repeat=10):
  F=tuple(sorted(x^(63*f) for x,f in zip(Q,a)))
  if F in seen:continue
  orb={tuple(sorted(perm(x,p) for x in F)) for p in perms}
  seen.update(orb)
  yield F,len(orb)
def digits(x):return ''.join(str(i) for i in C if x>>i&1)
if __name__=='__main__':
 for k,(F,u) in enumerate(orbits()):
  t=[sum(all(x>>i&1 for i in A)for x in F) for A in it.combinations(C,2)]
  d=[sum(x>>i&1 for x in F) for i in C]
  print(k,u,*map(digits,F),''.join(map(str,sorted(t))),d)
