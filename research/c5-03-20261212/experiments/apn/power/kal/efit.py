import numpy as np
A=np.loadtxt('ereg.txt',dtype=int)
for i,j in [(0,0),(1,0),(0,1),(1,1),(1,2)]:
 a=A[(A[:,3]==i)&(A[:,4]==j)]
 m,g,x,c,d,r,s,t,p,u,v,h,w,ii,jj=a.T
 q=g*g
 z=np.ones(len(q),dtype=int)
 features=[z,g,r,s,t,q,r*s,r*t,s*t,g*r,g*s,g*t,r*r,s*s,t*t]
 for y in [h,w]:
  f=np.stack(features,axis=1);b,res,rank,_=np.linalg.lstsq(f,y,rcond=None)
  print(i,j,len(q),rank,'std',round(np.linalg.norm(y)),round(np.linalg.norm(y-f@b)),'coeff',b.round(2) if np.linalg.norm(y-f@b)<1 else '')
  idx=np.nonzero(((r+1)%3)!=2)[0]
  print('zeros',sum(y==0),len(y))
 if i==j==0:
  print(a[:7])
