import numpy as np, cvxpy as cp,sys
q=int(sys.argv[1])
C=cp.Variable((q,q),symmetric=True)
l=cp.Variable((q,q),nonneg=True)
t=cp.Variable()
cons=[C>>0,C>=0]
for a in range(q):
 for b in range(a,q):
  cons+=[cp.SOC(l[a,b]+l[b,a],cp.hstack([2*cp.pos(1-C[a,b]),l[a,b]-l[b,a]]))] if False else [cp.geo_mean(cp.hstack([l[a,b],l[b,a]]))>=1-C[a,b]]
def parts(m,k,lb=1):
 if k<1 or m<lb:return
 for i in range(lb,m+1):
  yield [i-1]
  for u in parts(m-i,k-1,i):yield [i-1]+u
for i in range(q):
 for p in parts(q,i+1):
  cons+=[(i+1)*C[i,i]/2**.5+sum(l[i,j] for j in p)<=t]
prob=cp.Problem(cp.Minimize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(C.value,3));print(np.round(l.value,3))
