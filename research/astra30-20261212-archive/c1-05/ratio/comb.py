from modules import *
import cvxpy as cp
rows=[cp.Variable((len(c),len(c)),PSD=True) for m,c,t in fam]
charge=sum([cp.reshape(M.reshape((M.shape[0],-1))@cp.vec(B,order='C'),(q+len(rels),),order='C') for B,(m,c,M) in zip(rows,fam)])
l=cp.Variable((q,q),nonneg=True)
t=cp.Variable()
cons=[B>=0 for B in rows]
for n,(a,b,d) in enumerate(rels):
 cons+=[cp.geo_mean(cp.hstack([l[a-1,b-1],l[b-1,a-1]]))>=1-charge[q+n]]
def parts(m,k,lb=1):
 if k<1 or m<lb:return
 for i in range(lb,m+1):
  yield [i-1]
  for u in parts(m-i,k-1,i):yield [i-1]+u
for i in range(q):
 for p in parts(q,i+1):
  cons+=[charge[i]/2**.5+sum(l[i,j] for j in p)<=t]
prob=cp.Problem(cp.Minimize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(charge.value[:q],4));print(np.round(l.value,3))
print('dual',[(r,round(float(z.dual_value),3)) for r,z in zip(rels,cons[len(rows):]) if z.dual_value>.001])
