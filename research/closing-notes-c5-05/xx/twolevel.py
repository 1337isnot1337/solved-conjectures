from fractions import Fraction as Q
from math import comb
def test(m,t,h=1,g=Q):
 u=g(m-1,2);v=g((m-1)*(m-2),6)
 big=lambda r:r*v+comb(r,2)*u*u
 pair=lambda r:big(r)+2*r*v
 x=g(t,m);y=g(comb(t,2),m*m)
 a=1+x*(t-1)*u+y*big(t-2);b=t*u+x*big(t-1);c=big(t)
 A=x+y*(t-2)*h/2;B=1+x*(t-1)*h/2;C=g(t*h,2)
 det=2*A*C*b-B*(A*c+a*C)
 if det==0:return
 w=(2*B*a*c-b*(A*c+a*C))/det
 if w<=0:return
 p=t*m;k=t+1;n=p+1
 aa,bb,cc=a+w*A,b+w*B,c+w*C
 am,bm,cm=w*A/aa,w*B/bb,w*C/cc
 d=am-bm
 if d<=max(bm/k,(1-bm)/(n-k)):return
 dj=(1+d)/p;bj=(k-bm)/p
 if dj<=max(bj/k,(1-bj)/(n-k)):return
 r=aa*cc/bb**2
 es=(pair(t)/cc-2*(t*u+x*pair(t-1))/bb+(x*(t-1)*u+y*pair(t-2))/aa)/(t*comb(m,2))
 ea=es+w*((A-x)/aa-2*(B-1)/bb+C/cc)/(p*h/2)
 inside=h*ea+(m-1-h)*es
 ed=(2*dj+2*d/p-inside)/((t-1)*m)
 xx=A*c/(B*b)
 if xx<=1:return
 return m,t,h,w,am,bm,cm,r,es,ea,ed,m*ed-inside,xx
if __name__=="__main__":
 div=lambda x,y:x/y
 for i in range(1,16):
  h=2**i-1
  good=[]
  for t in range(3,100):
   for m in sorted(set([2*h+2,4*h+4,8*h+8,16*h+16,64*h+64,512*h+512,8192*h+8192,65536*h+65536])):
    a=test(m,t,h,div)
    if a:
     m,t,h,w,am,bm,cm,r,es,ea,ed,s,xx=a
     if ea>0 and ed>0 and es>0 and s>0 and ea*h<(h+1)*es:good.append(a)
  print(h,len(good),max(good,key=lambda a:a[-1],default=None))
