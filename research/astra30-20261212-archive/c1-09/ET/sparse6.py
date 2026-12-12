from newt import *
import secure,sys
j=np.load('faceB.z.npy');I=np.zeros(sz,bool);I[np.unique(X[j])]=True
Z=I[X].all(axis=1)
if len(sys.argv)>2:
 T=np.fromfile('danger.npy',dtype=np.int64,offset=128)
 I=T>0;Z=I[X].all(axis=1)
print('fixed',sum(I),sum(Z),flush=True)
q=np.repeat(I,30)
def pr(v):
 v[q]=0
 return proj(v)
secure.Z=Z;secure.p0=np.flatnonzero(q);secure.pr=pr
secure.solver('faceB.dat',sys.argv[1],.015,.015,1800)
