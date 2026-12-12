from strategic import *
from bases import E as FL
def refine(E):
 cand=set(E)
 for a,b in combinations(E,2):
  cand.update((a|b)^x for x in bits(a&b))
 return {e for e in cand if not any(y!=e and y&e==y for y in cand)}
if __name__=='__main__':
 for E in [FL, masks if False else [7,11,19,29,30]]:
  n=max(E).bit_length()
  R=refine(E)
  print(n,R,[check(n,R,t,True)for t in ['full','plain']])
  print('full clean pairs',[(s,((1<<n)-1)^s)for s in range(1<<n) if all(0<e&s<e for e in R)][:8])
