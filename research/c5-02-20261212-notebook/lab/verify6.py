from two import *
import ast
pool=ast.literal_eval(open('pool1').read())
poss=range(3,11,2)
def iterate(I):
 a=[(i,k) for i in I for k in poss]
 compat=[]
 for n,(i,k) in enumerate(a):
  mask=0
  for m,(j,l) in enumerate(a[:n]):
   if not valid({i:[k],j:[l]} if j!=i else {i:[l,k]}):mask|=1<<m
  compat.append(mask)
 for r in range(1<<len(a)):
  if any(r&q and r>>i&1 for i,q in enumerate(compat)):continue
  S=defaultdict(list)
  for j,(i,k) in enumerate(a):
   if r>>j&1:S[i].append(k)
  yield S
if __name__=='__main__':
 for p,T in pool:
  P=g(p);H={i:h for i,h,b in T};n=0
  for S in iterate(H):
   n+=1
   if not valid(S) or not feasible(S,P,H,True):
    print('FAIL',dict(S),p,H,flush=True);break
  else:print('ok',p,H,n,flush=True)
