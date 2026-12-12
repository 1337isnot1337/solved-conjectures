exec(open('simple.py').read().split('cons=[')[0])
mode=sys.argv[5] if len(sys.argv)>5 else 'a'
cons=[x+y<=1]
if opt==0:cons+=[y==0]
else:cons+=[y[q-1]==0,y[0]==0]
H=cp.Variable(q,nonneg=True)
t0=cp.Variable(q,nonneg=True);t1=cp.Variable(q,nonneg=True)
for n,(a,b,d) in enumerate(rels):
 i=a-1;j=b-1
 h=d/sqrt(a*b);k=triple(a,b,d)
 cons+=[h*cp.geo_mean(cp.hstack([x[i],x[j]]))+k*cp.geo_mean(cp.hstack([y[i],y[j]]))+cp.geo_mean(cp.hstack([l[i,j],l[j,i]]))>=t if not (a==1 and b==q or (q==4 and a==b==2)) else t>=0]
 if d==min(a,b) or (a==b and d==a-1):
  g=h*(x[i]+x[j])/2+k*(y[i]+y[j])/2
  cons+=[g+c*(H[i]+H[j])/2<=1]
for i in range(q):
 cons+=[x[i]+y[i]+H[i]<=1]
 if mode=='a':
  for p in parts(q,i+1):
   cons+=[sum(l[i,j] for j in p)<=H[i]]
 else:
  cons+=[t0[i]*(i+1)+t1[i]*q<=H[i]]
  for j in range(q):cons+=[l[i,j]<=t0[i]+(j+1)*t1[i]]
prob=cp.Problem(cp.Maximize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(x.value,5));print(np.round(y.value,5));print(np.round(l.value,5))
print(np.round(H.value,5))
if mode!='a':print(np.round(t0.value,5),np.round(t1.value,5))
