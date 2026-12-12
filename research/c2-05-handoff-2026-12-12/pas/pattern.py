import itertools as it, collections
P=((0,1,2),(2,3,4),(0,4,5),(1,3,5))
def canon(pi):return tuple(sorted(tuple(sorted(pi[i] for i in T))for T in P))
types=sorted(set(canon(pi)for pi in it.permutations(range(6))))
def ok(p,s):
 for a,b,c in p:
  if s[b]!=s[c]:return False
 return True
if __name__=='__main__':
 for i,p in enumerate(types):
  print(i,*(''.join(map(str,t)) for t in p), ' '.join(''.join(map(str,s))for s in it.product(range(2),repeat=6) if s[0]==0 and any(s) and ok(p,s)))
