exec(open('simple.py').read().split("cons=[")[0])
K=5/14
f0=2-sqrt(2)
sgrid=[(1,sqrt(2),sqrt(2)),(.5,.5,float(sys.argv[5])),(f0,f0,float(sys.argv[6]))]
H=cp.Variable(q,nonneg=True)
cons=[x+y+H<=1,y[0]==0,y[-1]==0]
bound={}
rr=[(a,b,d) for a in range(1,q+1) for b in range(1,q+1) for d in range(max(1,a+b-q),min(a,b)+1) if not a==b==d]
s=cp.Variable(len(rr),nonneg=True)
def price(a,b,d):return s[rr.index((a,b,d))]
for n,(a,b,d) in enumerate(rels):
 i=a-1;j=b-1
 h=d/sqrt(a*b);k=triple(a,b,d)
 g=h*cp.geo_mean(cp.hstack([x[i],x[j]]))+k*cp.geo_mean(cp.hstack([y[i],y[j]]))
 erl=cp.geo_mean(cp.hstack([price(a,b,d),price(b,a,d)]))
 if a==1 and b==q:
  cons+=[g+erl>=(1-K)/sqrt(2)-opt/1000]
 else:
  for p,f,r in sgrid:
   bound[(a,b,d,p)]=len(cons)
   cons+=[f*g+r*erl>=p-K+t]
 G=h*(x[i]+x[j])/2+k*(y[i]+y[j])/2
 cons+=[G+c*(H[i]+H[j])/2<=1]
C=[]
for a in range(1,q+1):
 i=2**a-1;J=[j for j in range(1,32) if j!=i and j&i]
 F=[[(a,j.bit_count(),(i&j).bit_count()) for j in C] for C in nx.find_cliques(nx.Graph([(j,k) for j,k in itertools.combinations(J,2) if j&k]))]
 # orbit over neighbor cliques
 orbs=sorted(set(tuple(sorted(c)) for c in F));C.append((orbs,cp.Variable(len(orbs),nonneg=True)))
 w=C[-1][1];cons+=[sum(w)<=H[a-1]]
 for e in rr:
  if e[0]!=a: continue
  _,b,d=e
  fac=comb(a,d)*comb(q-a,b-d)
  cons+=[sum(w[z]*c.count(e) for z,c in enumerate(orbs))>=fac*price(*e)]
prob=cp.Problem(cp.Maximize(t),cons)
print(prob.solve(solver='CLARABEL'));print(np.round(x.value,6));print(np.round(y.value,6));print(np.round(H.value,6))
for a in range(1,q+1):
 print('L',a,[(b,d,round(float(price(a,b,d).value/H.value[a-1]),5)) for t,b,d in rr if t==a])
print([(k,round(float(cons[i].dual_value),3)) for k,i in bound.items() if cons[i].dual_value>1e-3])
if 'v' in sys.argv:
 for a,(orbs,w) in enumerate(C):
  print(a+1,[(round(float(v/H.value[a]),5),[10*b+d for _,b,d in c]) for c,v in zip(orbs,w.value) if v>.00003])
