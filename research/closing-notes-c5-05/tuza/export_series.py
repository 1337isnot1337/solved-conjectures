from prog import *
import json
m=sys.argv[1] if len(sys.argv)>1 else 'all'
K=pickle.load(open('pkeys4.pickle','rb'));M=sp.load_npz('full4.npz')
if m=='all':v=np.load('prog4.npy')
else:v=sp.load_npz('proj'+m+'.npz').T@np.load('cert'+m+'.npy')
scores=v@M
stamp("score",scores.min(),scores.max())
D=Counter(dict(zip(K,map(int,v))))
def key(a):return ''.join(map(str,a))
def get(q):return D[0,red(q[:-1])+(0,),red(q)]
X={}
for y in product(range(6),repeat=4):
 if red(y)!=y or not Yvalid(y):continue
 r=[get(y+(i,)) for i in range(6)]
 X[key(y)]=[6*z-sum(r)for z in r]
def table(d,fn):
 out={}
 for q in product(range(6),repeat=d):
  if red(q)==q and (a:=fn(q)):out[key(q)]=a
 return out
def ph(t):
 a,b,c=t
 return sum(D[3,red(w)] for w in ((b,c,a),(c,a,b),(a,c,b)))-3*D[3,t]
out=dict(balance=D[5,],uniform=X,pair=table(2,lambda t:D[4,t]),permutation=table(3,ph),
 double=table(5,lambda t:D[6,2,t]))
for k in range(2,5):
 out[str(k)]=table(3,lambda t:D[2,k-1,0,t]-(D[6,k,t]if k>2 else 0))
print({k:len(x)if k!='balance' else x for k,x in out.items()})
Path('progression-weights.json').write_text(json.dumps(out,indent=2)+'\n')
