from bins3 import *
import sys
def test(al,C,s=S,h=H,fr=1.,la=la,typ=6,flags='xcrfsQADCMRaXFz',**kw):
 r=.5+(.5-u)/la;b=u-la*(r-u)
 tmax=(2*b+s*(1+h/3)-1)/(2*r-1)*fr
 print('aCshT',*(round(z,5)for z in [al,C,s,h,tmax]),flush=True)
 z=bins(alpha=al,tz=C/tmax,H=h,s=s,la=la,b=b,r=r,T=tmax,typ=typ,flags=flags)
 return run(z,**kw)
if __name__=='__main__':
 for al,C in [(1/3,nu[2]),(.3,.0651),(.3,.09),(.3,.12),(.3,.1495),(.32,.115),(.32,.144),(.27,.12)]:
  test(al,C,detail=True)
