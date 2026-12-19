from random import Random
from functools import lru_cache

rng=Random(20261214)
def find_cycle(E,A):
    s=len(E);r=len(A)
    @lru_cache(None)
    def dfs(last,entry,seenS,seenP):
        if seenS==(1<<s)-1 and seenP==(1<<r)-1:
            return 0 in (E[last] if last<s else A[last-s][1-entry])
        if last<s:
            for i,(a,b) in enumerate(A):
                if not (seenP>>i)&1:
                    if last in a and dfs(s+i,0,seenS,seenP|(1<<i)):return True
                    if last in b and dfs(s+i,1,seenS,seenP|(1<<i)):return True
            choices=E[last]
        else:
            choices=A[last-s][1-entry]
        for v in sorted(choices):
            if not (seenS>>v)&1 and dfs(v,0,seenS|(1<<v),seenP):return True
        return False
    return dfs(0,0,1,0)

counts={}
for d in (1,2,3):
  for r in (1,2,3,4):
    for rep in range(50):
      s=r+4*d+2
      V=set(range(s));E=[V-{a} for a in V]
      for _ in range(d):
        Q=rng.sample(list(V),s)
        for a,b in zip(Q[::2],Q[1::2]):
            E[a].discard(b);E[b].discard(a)
      if rep%3==0:
        N=set(rng.sample(list(V),r+d))
        A=[(N,N) for i in range(r)]
      elif rep%3==1:
        A=[tuple(set(rng.sample(list(V),r+d)) for _ in range(2)) for i in range(r)]
      else:
        P=rng.sample(list(V),r+d-1)
        A=[tuple(set(P)|{rng.choice(sorted(V-set(P)))} for _ in range(2)) for i in range(r)]
      assert find_cycle(E,A),(d,r,rep,E,A)
      counts[d]=counts.get(d,0)+1
print('Independent literal oriented layout search:',counts)
