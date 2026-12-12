from tr3 import *
def cut(al,C,s=S,h=H,fr=1.,la=la,typ=6,flags='xcrfsQADCMRaXFz',obj='both',**kw):
 r=.5+(.5-u)/la;b=u-la*(r-u)
 tmax=(2*b+s*(1+h/3)-1)/(2*r-1)*fr
 print('aCshT',*(round(z,5)for z in [al,C,s,h,tmax]),flush=True)
 z=bins(alpha=al,tz=C/tmax,H=h,s=s,la=la,b=b,r=r,T=tmax,typ=typ,flags=flags)
 def fn(v,t,m,j,g,x):
  if obj=='both':return (v in [4,6])*(la+g)/(1+la)
  if obj=='p':return v in [4,6]
  if obj=='a':return v==6
  if obj=='w':return g*(v in [4,6])
 res=run(z,objective=fn,**kw)
 if res.status==0:print('min',obj,res.fun,flush=True)
 return res
if __name__=='__main__':
 for al,C in [(.3,.0651),(.25,.0651),(.27,.09),(.29,.09),(.27,.12),(.31,.12),(.25,.12)]:
  cut(al,C,detail=True)
