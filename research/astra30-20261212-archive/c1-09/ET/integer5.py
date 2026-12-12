from flint import fmpq
from math import gcd,lcm
import struct
def npy(f,k):
 t=open(f,'rb').read()[128:]
 return list(struct.unpack('<'+str(len(t)//struct.calcsize(k))+k,t))
def read(f):
 with open(f+'.raw','rb') as ff:
  def take(n):return struct.unpack('<%di'%n,ff.read(4*n))
  n,m,nz,l=take(4);ptr=take(n+1);J=take(nz);D=take(nz)
 return [{J[k]:fmpq(D[k]) for k in range(ptr[i],ptr[i+1])}for i in range(n)]
def triang(f):
 R=read(f);P=[]
 for line in open(f+'.order'):
  i,j=map(int,line.split())
  v=R[i];R[i]={}
  d=v.pop(j)
  L={k:-y/d for k,y in v.items()}
  for r in R:
   if j not in r:continue
   y=r.pop(j)
   for k,x in L.items():
    q=r.get(k,0)+y*x
    if q:r[k]=q
    elif k in r:del r[k]
  P.append((j,L))
 assert not any(R)
 print('rank',len(P),'row',max(len(L)for j,L in P),'bits',max(int(abs(x.p)).bit_length() for j,L in P for x in L.values()),flush=True)
 return P
def rounded(P,Y,scale):
 z=[fmpq(round(s*scale))for s in Y]
 for j,L in reversed(P):z[j]=sum((v*z[k]for k,v in L.items()),fmpq(0))
 d=lcm(*(int(a.q)for a in z))
 W=[int(a.p)*(d//int(a.q))for a in z]
 g=gcd(*W);W=[a//g for a in W]
 print('scale',scale,'denom',len(str(d)),'digits',len(str(max(map(abs,W)))),'err',max(abs(y-u*g/d/scale)for u,y in zip(W,Y)),flush=True)
 return W
if __name__=='__main__':
 P=triang('cm5')
 Y=npy('faceciy.npy','d')
 for s in [10**6,10**9,10**12,10**15]:
  w=rounded(P,Y,s)
  open('int5.%d'%s,'w').write(' '.join(map(str,w)))
