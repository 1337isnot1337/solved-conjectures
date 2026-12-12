import os,sys,math,collections,itertools
from fractions import Fraction as F
from functools import lru_cache
def farey(n):
 a,b,c,d=0,1,1,n
 while c<=n:
  yield a,b,c,d
  if c==d:return
  k=(n+b)//d
  a,b,c,d=c,d,k*c-a,k*d-b
def speed(n,typ='M'):
 if typ=='M':
  return {q:0 for q in range(1,n+1) if q not in (4,16,48)}|{1.5:.25,4.5:.25,6:.5,12:.5,24:.5}
 if typ=='V':
  return {q:0 for q in range(1,n+1) if q not in (2,8,10,20,48,60)}|{1.5:.25,2.5:.25,4.5:.25,7.5:.25,22.5:.25,6:.5,12:.5,24:.5,30:.5}
def segments(k,b,N,T='M'):
 if T=='M':
  if b==4:return 6,8
  if b==8:return 12,8
  if b==16:return 24,32
  if b==32 and N>=64:return 64,32
  if b==6:
   a=1.5 if k%4==3 else 4.5
   return a,a
  if b in [12,24,48]:return b//2,b//2
 if T=='V':
  if b==2:return 3,4 # 3? no shifted 3, odd resources at 2
  if b==4:return 6,4
  if b==8:return 12,16
  if b==16:return 24,16
  if b==10:
   a=2.5 if k%4==3 else 7.5
   return a,a
  if b==20:return 30,40
  if b==40:return 80,40
  if b==6:
   a=1.5 if k%4==3 else 4.5
   return a,a
  if b==30:
   a=7.5 if k%4==3 else 22.5
   return a,a
  if b in (12,24,48,60):return b//2,b//2
 return b,b
def graph(N,T='M',seg=segments):
 edges=set()
 for k,b,i,d in farey(N):
  l,r=seg(k,b,N,T);u,v=seg(i,d,N,T)
  if l!=r:edges.add((r,l,0,b,b))
  edges.add((u,r,b*d,b,d))
 return edges
def cycle(N,edges,prt=False):
 # labels x_r-x_u <= 1/r + 1/u - N/(bd)
 V=list(set(i for e in edges for i in e[:2]))
 x={v:0.0 for v in V}
 p={}
 es=[(u,r,1/u+1/r-(N/q if q else 0),b,d)for u,r,q,b,d in edges]
 for _ in V:
  a=None
  for u,r,c,b,d in es:
   if x[r]>x[u]+c-1e-11:
    x[r]=x[u]+c-1e-11;p[r]=(u,r,b,d,c);a=r
  if a==None:return True,{v:x[v]-x[1]for v in V}
 for _ in V:a=p[a][0]
 H=[];i=a
 for itr in range(30):
  H.append(p[i]);i=p[i][0]
  if i==a:break
 if prt:print(N,round(sum(e[-1]for e in H),7),H)
 return False,H
def critical(N,E):
 # maximum w where x exists, inferred by successively adding cycles
 w=N+1.000001
 best=None
 for itr in range(30):
  ok,H=cycle(w,E)
  if ok:return w,best,H
  den=sum(1/(b*d)for u,r,b,d,c in H if b!=d)
  wn=sum(1/u+1/r for u,r,b,d,c in H)/den
  if abs(wn-w)<2e-6:return wn,H,{}
  w=wn-1e-6;best=H
if __name__=='__main__':
 for n in range(59,97):
  e=graph(n);w,h,x=critical(n,e)
  print(n,round(w-n,5),[(u,r,b,d)for u,r,b,d,c in h]if h else '')

