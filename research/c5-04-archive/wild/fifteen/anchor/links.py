from l import *
from g import grams
import scipy.linalg as la
from pathlib import Path
from collections import Counter
from itertools import combinations,permutations
import pickle

def links():
 # One distinguished block and the triple/six-set flags containing it
 s=np.load('../red.npz')
 ids=s['s'];basis=np.column_stack((s['b'],s['W']));h=basis.shape[1]
 inv=dict(zip(ids,range(len(ids))))
 eq=[]
 scale=np.array([.23**a*.103**b for a,b in zip(A,B)])
 for i,m,n in read('lifted'):
  if m in inv:eq.append(({i:1,N+i:1},inv[m]))
  if n in inv:eq.append(({N+i:1},inv[n]))
 for k in range(2):
  for (i,t),r in ex.items():
   row=Counter(r);row[i]-=(51-k,24-4*k)[t]
   eq.append(({k*N+j:w for j,w in row.items()if w},None))
 C,x=mat([(q,0)for q,w in eq],2*N)
 S=np.tile(scale,2)
 E=C.toarray()*S
 R=np.array([basis[i]if i is not None else np.zeros(h) for q,i in eq])
 den=np.maximum(np.linalg.norm(E,axis=1),1.e-15)
 E/=den[:,None];R/=den[:,None]
 print('begin rank',E.shape,time.process_time(),flush=True)
 q,r,j=la.qr(E.T,mode='full',pivoting=True)
 k=sum(abs(np.diag(r))>1.e-9)
 base=q[:,:k]@la.solve_triangular(r[:k,:k].T,R[j[:k]],lower=True)
 excess=(E@base-R)
 print('additional consistency',np.max(abs(excess)),time.process_time(),flush=True)
 val,Q=la.eigh(excess.T@excess)
 cons=Q[:,val>1e-11].T
 P=np.column_stack((base,q[:,k:]))*S[:,None]
 print('rank',k,'basis',P.shape,'extra',cons.shape,time.process_time(),flush=True)
 np.savez('reduced.npz',P=P,cons=cons)

def makegrams():
 z=np.load('reduced.npz');Z=z['P']
 out=[]
 for sh,n,G in grams():
  for k in range(2):
   C=Z[k*N:(k+1)*N]
   v0=(G@np.array([.23**a*.10**b for a,b in zip(A,B)])).reshape(n,n)
   base=np.abs(np.diag(v0))
   w=1/np.sqrt(np.maximum(base,1e-12*base.max(initial=1)))
   L=(G@C).reshape(n,n,-1)*w[:,None,None]*w[None,:,None]
   F=L.reshape(n,-1)
   v,U=la.eigh(F@F.T)
   ix=v>max(1e-15,1e-11*v.max(initial=0.));m=ix.sum()
   if not m:continue
   t=U[:,ix]/(v[ix]**.25)
   R=np.einsum('ia,ijk,jb->abk',t,L,t,optimize=True)
   a,h=np.tril_indices(m)
   V=R[a,h,:]*np.where(a==h,1.,np.sqrt(2.))[:,None]
   V[abs(V)<1e-10]=0.
   out.append((k,sh,int(m),V))
 print('anchor blocks',len(out),sum(len(V)for k,sh,m,V in out),time.process_time(),flush=True)
 pickle.dump(out,open("anchorps.pkl","wb"))
def localgraph():
 # Mark one central loop value and specify a subset of the other four nodes and incident edges.
 base=[7,56,448,3584]
 ix={tuple(sorted(v)):i for i,v in enumerate(P)}
 orbit={}
 for h in range(256):
  m=h&15;n=h>>4;e=(m.bit_count(),n.bit_count(),(m&n).bit_count())
  if e[0]+e[1]>4:continue
  orbit.setdefault(e,[]).append(h)
 # Match to graph moment via reference block sets
 lift={int(i):int(j)for i,j,p in read('lifted')}
 out=[]
 for i,v in enumerate(P):
  q=list(set(p&4095 for p in v))
  if any(a&b for a,b in combinations(q,2)):continue
  e=(A[i],B[i],len(v)-len(q))
  if e not in orbit:continue
  out.append((i,e,orbit[e]))
 print('graph',len(out),len(orbit));assert len(out)==len(orbit)
 pickle.dump(out,open("anmap.pkl","wb"))
if __name__=='__main__':localgraph();links();makegrams()
