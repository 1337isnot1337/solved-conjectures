from joint import *
def preprocess():
 s=bcode(graphs,qmap)
 A=np.zeros(32768,np.int32)-1;Q=A.copy()
 for i in range(len(graphs)):
  A[s[i]]=i
  Q[s[i]]=np.arange(120)
 assert min(A)>=0
 v=np.argsort(pmap,axis=1).astype(np.int32)
 to=np.stack([pmap[s[i]==z].min(axis=0) for i,z in enumerate(graphs)])
 with open('arr','wb')as f:
  for a in [A,Q,hit,v,to]:np.asarray(a,np.int32).tofile(f)
def check(path='stat',only=1):
 ct=np.fromfile(path,'i4').reshape(-1,n)/1401400
 pr=ct.sum(axis=1)/15
 g,t,w=classes(only)
 x=ct[g,t]
 raw=[x,np.array([1,0,0,0,0]),pr]
 for s in (2,3):
  A,Y=condition(g,t,only,s)
  b=A@x
  m=Y.sign().T@b
  print('regroup',s,np.max(abs(b-Y@m)),flush=True)
  raw.append(m)
 A,b,W,k=matrices(only)
 z=np.hstack(raw)
 e=A@z-b
 print('all',np.max(abs(e)),sum(abs(e)>1.e-9),'empty',pr[0],flush=True)
 if only:assert max(abs(e))<1.e-9
if __name__=='__main__':preprocess() if len(sys.argv)==1 else check(*sys.argv[1:])
