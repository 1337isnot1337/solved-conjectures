from bincode import *
from math import comb
# Vectors counts per s,t, root spectrum g counts.
m=8+8*6+9+7*8
U=np.eye(m);A=U[:8];p=U[8:56].reshape(6,8,-1);V=U[56:65];p0=U[65:].reshape(7,8,-1)
M=2048
E=[];G=[]
def eq(c,v=0):E.append((c,v))
def ge(c,v=0):G.append((c,v))
eq(A.sum(axis=0),M);eq(A[0],1);eq(A[7])
for k in K[1:50]:
 ge(k@A,0)
ge(K[5]@A,20790*M)
eq(t@A-M*V[8]);eq(h@A-M*V[2]);eq(V[1]-14*V[8])
ge(t*h@A);ge((h*h)@A,14472*M)
ge(-V[8],-1);eq(V.sum(axis=0),99)
for s,r in enumerate([0]+list(range(36,57,4))):
 z=p0[s] if s==0 else p[s-1]
 eq(z.sum(axis=0)-(99-r)*A[s]);eq(np.arange(8)@z-7*r/2*A[s]);eq((np.arange(8)**2)@z-r*(r-22)/2*A[s])
 if s==0:continue
 for k in range(8):
  if r==36 and k!=2 or 8*k>r or r-8*k>12*(7-k) or r==56 and k==0 or r==40 and k>=5:
   eq(z[k])
for k in range(8):
 coeff=[8*comb(7,k)]+[16*sum(comb(r,a)*comb(7-r,k-a)for a in range(0,min(k,r)+1,2))for r in range(1,8)]+[16*comb(7,k)]
 eq(p[:,k].sum(axis=0)+p0[0,k]-np.array(coeff)@V)
# goal
def run(obj,extr=[],gtr=[]):
 a,b=zip(*[(k/max(abs(k)),v/max(abs(k))) for k,v in E+extr])
 l,r=zip(*[(k/max(abs(k)),v/max(abs(k))) for k,v in G+gtr])
 res=linprog(obj,A_ub=-np.array(l),b_ub=-np.array(r),A_eq=a,b_eq=b,method='highs')
 if not res.success:print('infeasible',res.message[:39]);return None
 x=res.x
 print('a',np.round(A@x,1),'v',np.round(V@x,1),'D^2',round(h*h@A@x/M,1),'nD',round(t*h@A@x/M,1))
 return x
if __name__=='__main__':
 for obj in [A[6],A[1],-V[2],-h*h@A,-V[8],t*h@A]:
  x=run(obj)
  if x is not None and (obj==A[6]).all():print(np.round(p@x))
