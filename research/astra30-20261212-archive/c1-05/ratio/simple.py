exec(open('modules.py').read().split('fam=[]')[0])
import cvxpy as cp
c=float(sys.argv[3]); opt=int(sys.argv[4])
t=cp.Variable()
l=cp.Variable((q,q),nonneg=True);x=cp.Variable(q,nonneg=True);y=cp.Variable(q,nonneg=True)
def triple(a,b,d):
 z=comb(a,2)*(q-a)*comb(b,2)*(q-b)
 return ((a-d)*(b-d)*d+comb(d,2)*(q-a-b+d))/sqrt(z) if z else 0
def parts(m,k,lb=1):
 if k<1 or m<lb:return
 for i in range(lb,m+1):
  yield [i-1]
  for u in parts(m-i,k-1,i):yield [i-1]+u
cons=[x+y<=1]
if opt==0:cons+=[y==0]
else:cons+=[y[q-1]==0,y[0]==0]
z=cp.Variable(q,nonneg=True)
for n,(a,b,d) in enumerate(rels):
 i=a-1;j=b-1
 h=d/sqrt(a*b);k=triple(a,b,d)
 cons+=[h*cp.geo_mean(cp.hstack([x[i],x[j]]))+k*cp.geo_mean(cp.hstack([y[i],y[j]]))+cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=t]
 if d==min(a,b) or (a==b and d==a-1):
  g=h*(x[i]+x[j])/2+k*(y[i]+y[j])/2
  cons+=[g<=z[i],g<=z[j]]
for i in range(q):
 for p in parts(q,i+1):
  cons+=[x[i]+y[i]+sum(l[i,j] for j in p)<=1,z[i]+c*sum(l[i,j] for j in p)<=1]
prob=cp.Problem(cp.Maximize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(x.value,5));print(np.round(y.value,5));print(np.round(l.value,5))
