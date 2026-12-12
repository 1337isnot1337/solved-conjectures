import pickle, numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
import os
from itertools import combinations_with_replacement as cwr
p=float(os.getenv('P','.29'));m=.08
out=pickle.load(open('xy23data','rb'))
X=np.load('wide29.npy')[-410:]
def obs(k,ind=False):return out[(ind,tuple(k))]@X/p
n=int(os.getenv('N','15'))
a=np.array([(i,j) for i in range(n+1) for j in range(n-i+1)])
V=len(a)
c,d=(a[:,0]+a[:,1])/n,(a[:,0]-a[:,1])/n
ii,jj=np.where(np.max(a[:,None,:]+a[None,:,:],axis=2)<=n)
e,VN=len(ii),V
# variables (distribution of a,b) and (a,b,a',b' conditional on edge). edge mass/2.
# common normalization total = p. 
LO=[]; A=[]
def row(w1=0,w2=0,r=0):
 A.append(np.r_[w1+np.zeros(V),w2+np.zeros(e)])
 LO.append(r)
for i in range(6):
 for j in range(0,6-i,2):
  row(c**i*d**j,0,obs([0]*i+[1]*j)/p**(i+j))
# sym orientations (a↔b)
# use p weights for edge mass. Couple exact marginal.
for i in range(V):
 row(-1.*(np.arange(V)==i)*(1.-c), ((ii==i)*1.+(jj==i)*1.)/2)
rlen=len(A)
for i,j,k,l in [(ct.count(0),ct.count(1),ct.count(2),ct.count(3)) for t in range(2,5) for ct in cwr(range(4),t)]:
 if (j+l)%2 or (i,j)<(k,l) or (k+l)==0:continue
 f,g=c**i*d**j,c**k*d**l
 row(0,(f[ii]*g[jj]+g[ii]*f[jj])/2,obs([0]*i+[1]*j+[2]*k+[3]*l,True)/p**(i+j+k+l+1))
A=sp.csr_matrix(np.array(A))
b=np.asarray(LO)
print('size',A.shape,A.nnz, 'p',p,flush=True)
def solve(y,w=None,M=A,rhs=b):
 u=linprog(y,A_eq=M,b_eq=rhs,method='highs-ds',options={'threads':1})
 return u
def cuts(f,zero=None):
 # gain from D. if zero count estimated by Jensen way for upper residual? can use zero bound tree.
 y=np.r_[p*f*d,-p*.5*f[ii]*f[jj]]
 return y
def run():
 best=0.
 print('need',p/2-.012205104147309267/p-.08,flush=True)
 for k in [2,3,4,5,6,7,8,9,10,11,12,15,18]:
  f=np.clip(d*n/k,-1.,1.)
  g=solve(cuts(f))
  if not g.success:
   print(g.message);break
  print(k,g.fun,flush=True)
  if g.fun>best:best=g.fun;y=g.x
 else:
  for h in [1,2,3,4,5,6]:
   for l in [0,1,2]:
    f=np.clip(d/(h*.06+(.45-c)*l*.1),-1.,1.)
    g=solve(cuts(f))
    if not g.success:break
    if g.fun>best:best=g.fun;y=g.x
  print('best',best)
  pts=sorted([(i+j,i-j,round(u,6)) for (i,j),u in zip(a,y) if u>1e-4],key=lambda x:-x[-1])
  print(pts[:18])
  return
 I=sp.eye(len(b),format='csr')
 g=solve(np.r_[np.zeros(V+e),np.ones(2*len(b))],M=sp.hstack((A,I,-I)))
 print('infeas',g.fun,flush=True)
if __name__=="__main__":run()
