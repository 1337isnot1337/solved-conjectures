from base import *
import sys
def analyze(x):
 def R(y):return float(x[:D]@lin(y))
 def report(t,row):print(t,*['%.7g'%u for u in row])
 K=E(0,2)*E(1,2)
 def cik(n):return np.prod([E(i,(i+1)%n) for i in range(n)],axis=0)
 d=R(E(0,1));t=R(cik(4))
 report('d,c4,c5,c6,edge-cut,c4-ceil',[d,t,R(cik(5)),R(cik(6)),d/2-t/d,d*(d/2-.08)])
 def moments(z,den,lab):
  v=z; vals=[R(v)]
  for j in range(2,6):
   v=v*den(j)
   vals.append(R(v))
  a=np.array(vals)/vals[0]
  sigma=np.sqrt(max(0,a[2]-a[1]**2))
  report(lab,[*vals[:1],a[1],sigma,*a[2:]])
 moments(1-E(0,1),lambda i:E(0,i)*E(1,i),'K')
 moments(1-E(0,1),lambda i:E(0,i)*(1-2*E(1,i)),'gap')
 moments(np.ones(len(G)),lambda i:E(0,i)-2*M(0,i),'signed')
 moments(M(0,1),lambda i:E(0,i)-2*M(0,i),'signed|same')
 moments(E(0,1)-M(0,1),lambda i:E(0,i)-2*M(0,i),'signed|cross')
 moments(np.ones(len(G)),lambda i:1-2*Z(i),'balance')
 for k in range(2,6):
  graph=(G&((1<<(k*(k-1)//2))-1))
  v=np.ones(len(G))
  for j in range(k):v*=1-E(j,k)
  key=np.unique(graph)
  keys=[g for g in key if g==min(permute(int(g),p) for p in permutations(k))]
  a=np.bincount(graph,weights=(x[:D]/w)[c]);b=np.bincount(graph,weights=(x[:D]/w)[c]*v)
  print('miss',k,*[(int(i),round(float(b[i]/a[i]),4)) for i in keys if a[i]>1e-10])
if __name__=='__main__':
 for f in sys.argv[1:]:print(f);analyze(np.load(f))
