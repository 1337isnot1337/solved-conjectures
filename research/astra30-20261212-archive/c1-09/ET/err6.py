from integer5 import *
import numpy as np,pickle
from sys import argv
f=argv[1]
P=[(i,{k:fmpq(a,b)for k,a,b in L})for i,L in pickle.load(open(f+'.fl','rb'))]
h=np.fromfile(f+'.raw',dtype=np.int32)
V=h[-h[1]:]
Y=np.fromfile(f+'.dat')
H=np.load('autmap.npy')
Z=np.fromfile('O5.dat',np.uint8).reshape(-1,10)
S=np.fromfile('S6.dat',dtype=np.uint16).reshape(-1,6,2)
j=np.load(f+'.z.npy')
for a in [10**8,10**9,10**10,10**11,10**12]:
 z=[fmpq(round(s*a))for s in Y[V]]
 for i,L in reversed(P):z[i]=sum((v*z[k]for k,v in L.items()),fmpq(0))
 d=lcm(*(int(b.q)for b in z))
 W=(Y.reshape(-1,6)*a).round().astype(np.int64)
 print('scale',a,'d',d,'max',np.max(abs(W)),flush=True)
 W=(6*W-W.sum(1)[:,None]).ravel()*d
 D=np.array([float(b)/a for b in z]);print("Y compare",np.quantile(abs(D-Y[V]),[.25,.5,.8,.9,.95,.99,1.]), "minmax",min(D),max(D),flush=True);continue
 W[V]=[int(b.p)*(d//int(b.q))*6 for b in z]
 W=W[H]
 assert not W.reshape(-1,6).sum(1).any()
 g=np.gcd.reduce(W);W//=g
 print('err',np.max(abs(Y-W*g/(a*6*d))),'max',np.max(abs(W)),flush=True)
 assert np.max(abs(W))<2**57
 score=np.zeros(len(S),np.int64)
 for i in range(6):
  k=S[:,i,0].astype(np.int32)*30;r=S[:,i,1].astype(np.int32)
  for b in reversed(range(5)):
   score+=W[k+6*b+r%6]
   r//=6
 print('min',score.min(),'max',score.max(),'zero',sum(score==0),'nonzero min',min(score[score!=0]),'all 0',score[0],flush=True)
 assert not np.any(score[j])
 if min(score)>=0 and sum(score==0)==len(j) and score[0]>0:
  with open('balanced-weights.txt','w')as out:
   for w,R in zip(Z,W.reshape(-1,30)):print(''.join(map(str,w)),*R,file=out)
  np.save('et6score',score)
  break
