from bins4 import *
import sys
def test(al,C,s=S,h=H,fr=1.,la=la,typ=6,flags='xcrfsQADCMRaXFz',cap=1,**kw):
 r=.5+(.5-u)/la;b=u-la*(r-u)
 tmax=(2*b+s*(1+h/3)-1)/(2*r-1)*fr
 print('aCshT',*(round(z,5)for z in [al,C,s,h,tmax]),flush=True)
 z=bins(alpha=al,tz=C/tmax,H=h,s=s,la=la,b=b,r=r,T=tmax,typ=typ,flags=flags,cap=cap)
 return run(z,**kw)
if __name__=='__main__':
 for flags in ['xcDAFzX','xcrfsQADCMRaXFz']:
  print(flags,flush=True)
  for al,C in [(.27,.0651),(.255,.0651),(.29,.0651),(.25,.075),(.26,.08),(.27,.075),(.25,.09),(.3,.0651)]:
   test(al,C,detail=True,flags=flags)
