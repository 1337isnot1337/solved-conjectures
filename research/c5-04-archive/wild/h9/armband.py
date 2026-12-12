import numpy as np
from nocat import trans
def arm_bands(L):
 sy=L.sy
 total=[np.zeros_like(H)for H in L.arms]
 L.armband=[]
 for band,H,g,I in L.byband:
  N=len(I)
  A=np.eye(N+3);o,b,u,e=A[:4];d,x,y,v=A[-4:];w=u-v
  star=band==28;S=A[4]if star else b*0
  C=np.stack([o,e,b,u,x,y,v])
  mats=[]
  for r in range(4):
   K=np.zeros((N+3,N+3,len(sy.one)));K[:N,:N]=H[r]
   K[-1,:N]=K[:N,-1]=(H[r][2]+H[r][-1])/2
   for i in range(N,N+3):
    for j in range(N if i==N+2 else int(r>0),i+1):
     if star and r>=2 and j==4:continue
     if star and not r and j==4:K[i,j]=K[j,i]=K[i,0]/3
     else:K[i,j]=K[j,i]=sy.var(('bandarm',band,r,i,j))
   total[r]+=np.tensordot(C,np.tensordot(C,K,axes=1),axes=(1,1))
   ix=[j for j in range(int(r>0),N+3) if not(star and r>=2 and j==4)]
   sy.psd.append((('bandarm',band,r),K[ix][:,ix]))
   mats.append(K)
  L.armband.append((band,mats))
  def bil(B,a,b):return np.einsum("i,j,ijk->k",a,b,B)
  err=(sum(t[3,3]for t in H)-H[0][0,3])/2
  j=np.r_[g[1],0.,0.,0.];jt=np.r_[g[-1],0.,0.,0.]
  # Every term below is nonnegative before averaging over the distinguished outside triple.
  comp=[o-b,b-x,b-y,x+y-b,v-x,w-y,e,v-e,b-S]+([S]if star else [])
  Uext=[np.r_[col,0.,0.,0.] for col in g[1:]]
  for l in range(4):
   R=sum(c*mats[r]for r,c in enumerate(trans(9,3,3)[0][l]))
   if l==3:
    for a,z in [(x,x-o),(y,y-o),(x,b-o),(y,b-o),(e,x-o),(v,x-o),(w,y-o),(v,b-o),(w,b-o)]:
     sy.eq.append(bil(R,a,z))
    sy.eq.append(bil(R,x,y)-bil(R,o,x+y-b))
    for a in (v-e,w,v,w-jt):
     sy.ge.append(bil(R,a,a-o))
    sy.eq.append(bil(R,jt,y-o))
   for i,p in enumerate(comp):
    for q in comp[:i+1]:
     if np.any(p[-3:]) or np.any(q[-3:]):sy.ge.append(bil(R,p,q))
    sy.ge.append(bil(R,x-e,p)+err*(L.n if i in (4,5,7) else 3 if i==6 else 1))
   for p in Uext:
    for q in (b-x,b-y,x+y-b,v-x,w-y,w-jt):
     sy.ge.append(bil(R,p,q))
 for r,X in enumerate(L.arms):
  for i in range(4,7):
   for j in range(i+1):sy.eq.append(total[r][i,j]-X[i,j])

