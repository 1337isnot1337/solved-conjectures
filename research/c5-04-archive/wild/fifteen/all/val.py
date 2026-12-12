from setup import *
from p15 import rows,types
from g import grams
import scipy.linalg as la
def test(path):
 v=np.load(path)
 eq,ie,cls,n,sel=setup(True,4,4)
 ys=np.array([[1,*rows(types[i])[:2]]for i in [0,3,4]])
 ie+=[({0:-r[0],15:-r[1],14:-r[2]},0.)for r in np.linalg.inv(ys).T]
 M,y=mat(eq,n);J,w=mat(ie,n)
 print('res',np.max(abs(M@v-y)),np.max(J@v-w),np.min(v[:N]),np.min(v[N+1:]),time.process_time(),flush=True)
 idx=np.load('idx4.npy');basis=sp.load_npz('basis4.npz');E=sp.load_npz('eq4.npz')
 x=v[idx]/basis[idx].diagonal()
 print('extra',np.max(abs(basis@x-v[:N])),np.max(abs(E@x)),time.process_time(),flush=True)
 c=np.array([.230769**a*.104895**b for a,b in zip(A,B)])
 worst=[0,0,0];count=0
 for sh,n,G in grams():
  raw=(G@c).reshape(n,n)
  d=1/np.sqrt(np.maximum(1.e-10,np.abs(np.diag(raw))))
  K=(G@v[:N]).reshape(n,n)
  val=la.eigvalsh(K)
  R=la.eigvalsh(K*d[:,None]*d[None,:])
  if min(R)<-1.e-8:print('neg',sh,min(R),R[-1],flush=True)
  worst=[min(worst[0],val[0]),min(worst[1],R[0]),min(worst[2],R[0]/max(1.,R[-1]))]
  count+=1
 print(count,'worst',worst,'cpu',time.process_time(),flush=True)
 display(v,cls)
if __name__=='__main__':test(sys.argv[1])

