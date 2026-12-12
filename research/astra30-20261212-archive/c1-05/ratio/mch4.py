from pr5 import *
def hl(e,c,A,beta=.3,m=.501):
 q=np.r_[np.linspace(m,1,350),2-np.sqrt(2)][:,None]
 h=np.maximum(2*q-1,np.r_[np.linspace(1/6,2,410),1+np.arange(0,31)/1000,2][None,:])
 valid=(h>=q-1/3)
 r=np.interp(q,[.501,.5858,1],[0,.358,1.4121] if e[0]==2 else [.021,.244,.917])
 H=np.minimum(h,2*q)
 J=np.maximum.reduce([2*q-1+0*h,q-1/3+0*h,4*q-1-h,0*h])
 B=r*np.sqrt(2*q/H)
 b=np.minimum(.9999999,r/np.sqrt(H*J))
 y=np.sqrt(b/(1-b))
 d=np.minimum(1-q+0*h,(1-2*q+h)/2)
 eps=np.minimum(2*(1-q)+0*h,(1-2*q+h)/2)
 sm=y*c*np.sqrt(eps/((beta-c*c)*h))
 # maximize U sqrt(p)-V n, n=max(0,p+q-1, 2(p+q)-1-h)
 u=np.sqrt(c/h);v=A/np.sqrt(4*q)
 z=y/np.sqrt(1-c*m/h)
 def f(p):return u*np.sqrt(p)-v*np.maximum(0,np.maximum(p+q-1,2*(p+q)-1-h))
 p0=d;p1=np.clip(1+h-1-q,d,m)
 # n1=p+q-1; n2=2*(p+q)-1-h; cut at h-q
 r1=f(np.clip((u/(2*v))**2,p0,p1));r2=f(np.clip((u/(4*v))**2,p1,m))
 def test(u,v):
  return np.where(u>=c/(4*v*v),np.sqrt(c*u),c/(4*v)+v*u)
 V=A*np.sqrt(h/(4*q))
 big=y*np.minimum(test(1-q,V),test((h+1-2*q)/2,2*V))/np.sqrt(h-c*m)
 for a in [sm,big]:
  i,j=np.unravel_index(np.argmax(valid*a),a.shape)
  print(e,A,round(a[i,j],5),'q,h,eta',np.round([q[i,0],h[i,j],y[i,j]],5))
def high(a,b,A,s0=.002):
 z=np.r_[np.linspace(s0,.2,180),.1716,np.linspace(.2,1.,190)]
 s=z[:,None];t=z[None,:];m=.5*(s+t)
 def parts(edge,s):
  r=R(*edge,(s+1)/2)
  H=1+np.minimum(s,m)
  B=r*np.sqrt((1+s)/H)
  L=r*r/H
  Z=np.maximum(np.minimum(1+s-B,1.5*B),np.sqrt(((1+s)/2-1/3)*(1+s)) - B)
  return L,B,Z
 l,u,z1=parts(a,s);k,v,z2=parts(b,t)
 d1=np.maximum(np.sqrt(l*v),np.sqrt(k*u))/(A*m)
 d2=np.maximum(0,np.sqrt(u*v)-A*m)/np.sqrt(z1*z2)
 def txt(d):
  i,j=np.unravel_index(np.argmax(d),d.shape)
  return (round(d[i,j],4),round(z[i],4),round(z[j],4))
 print(a[:2],b[:2],A,txt(d1),txt(d2))
if __name__=='__main__':
 for e,A in [((2,3,1),1.53),((3,3,1),1.53)]:hl(e,.042,A)
