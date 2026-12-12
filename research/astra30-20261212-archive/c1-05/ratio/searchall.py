from full import *
import cvxpy as cp
def parts(m,k,lb=1):
 if k<1 or m<lb:return
 for i in range(lb,m+1):
  yield [i-1]
  for u in parts(m-i,k-1,i):yield [i-1]+u
rows=[cp.Variable((len(c),len(c)),PSD=True) for m,c,t in fam]
charge=sum([cp.reshape(M.reshape((M.shape[0],-1))@cp.vec(B,order='C'),(q+len(rels),),order='C') for B,(m,c,M) in zip(rows,fam)])
c=float(sys.argv[3]);opt=int(sys.argv[4])
l=cp.Variable((q,q),nonneg=True)
t=cp.Variable()
K=.3571 if q==5 else 2/7
f0=float(sys.argv[5])
sgrid=[(1,sqrt(2),sqrt(2)),(.5,.5,0),(f0,f0,sqrt((2*f0-1)*(2*f0)))]
H=cp.Variable(q,nonneg=True)
cons=[B>=0 for B in rows]+[charge[:q]+H<=1]
bound={}
for n,(a,b,d) in enumerate(rels):
 i=a-1;j=b-1;g=charge[q+n]
 cons+=[g+c*(H[i]+H[j])/2<=1]
 if a==1 and b==q or (q==4 and a==b==2):
  if opt>0:
   cons+=[g+cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=(1-K)/sqrt(2)-opt/1000]
  continue
 for p,f,r in sgrid:
  bound[(a,b,d,p)]=len(cons)
  cons+=[f*g+r*cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=p-K+t]
for i in range(q):
 for p in parts(q,i+1):cons+=[sum(l[i,j] for j in p)<=H[i]]
prob=cp.Problem(cp.Maximize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(charge.value,5));print(np.round(l.value,5));print(np.round(H.value,5))
print([(k,round(float(cons[i].dual_value),3)) for k,i in bound.items() if cons[i].dual_value>1e-3])
