exec(open('simple.py').read().split("cons=[")[0])
K=0.3571 if q==5 else 2/7
f0=float(sys.argv[5])
sgrid=[(1,sqrt(2),sqrt(2)),(.5,.5,0),(f0,f0,sqrt((2*f0-1)*(2*f0)))]
H=cp.Variable(q,nonneg=True)
cons=[x+y+H<=1,y[0]==0,y[-1]==0]
bound={}
for n,(a,b,d) in enumerate(rels):
 i=a-1;j=b-1
 h=d/sqrt(a*b);k=triple(a,b,d)
 g=h*cp.geo_mean(cp.hstack([x[i],x[j]]))+k*cp.geo_mean(cp.hstack([y[i],y[j]]))
 if d==max(1,a+b-q):
  if a==1 or (q==4 and a==b==2):
   if opt>0 and b==q:
    cons+=[g+cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=(1-K)/sqrt(2)-opt/1000]
   continue
  for p,f,r in sgrid:
   bound[(a,b,p)]=len(cons)
   cons+=[f*g+r*cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=p-K+t]
 if d==min(a,b) or (a==b and d==a-1):
  g=h*(x[i]+x[j])/2+k*(y[i]+y[j])/2
  cons+=[g+c*(H[i]+H[j])/2<=1]
for i in range(q):
 for p in parts(q,i+1):cons+=[sum(l[i,j] for j in p)<=H[i]]
prob=cp.Problem(cp.Maximize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(x.value,5));print(np.round(y.value,5));print(np.round(l.value,5));print(np.round(H.value,5))
print([(k,round(float(cons[i].dual_value),3)) for k,i in bound.items() if cons[i].dual_value>1e-3])
