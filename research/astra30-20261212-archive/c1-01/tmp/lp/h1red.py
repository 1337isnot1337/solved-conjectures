from binsH import *
def case(la0=la,ma=.54,fr=.8,al=None,C=None,flags='xcDFrfs',cap=1,omit=(),cheap=False,bn=None):
 r=.5+(.5-u)/la0;b=u-la0*(r-u)
 T=fr*(2*ma-1)/(2*r-1)
 s1=1.5*(ma-b)
 if T<la0-1e-8:return
 if C is None:omit=tuple(omit)+('Zinc','vZ','Zlabel','Zroot','zzlab')
 if al is None:omit=tuple(omit)+('a','amaxroot','ta','conditionalA')
 if bn is None:bn=[(-1,-1),(-1,0),(0,0),(0,1),(1,1)]
 if cheap:flags+='F'
 prob=bins(alpha=al or .3,tz=C/T if C else .1,H=1.,s=s1,r=r,b=b,la=la0,T=T,bins=bn,flags=flags,cap=cap,omit=omit)
 return prob
examples=[(2.626137,.549543,.748895,.426551,.110814),(2.441518,.54933,.625248,.423723,.109051),(la,.54,.8,.40,.094),(1.6,.53,.65,.36,.09),(1.3,.545,.5,.399,.133),(2.5,.567,.75,.43,.16)]
def runs():
 for flags in ['xcDFrfs','xcDF','xcrfsQADCMRaXFz']:
  for cap in [1,2]:
   print(flags,cap,flush=True)
   for l,m,f,a,c in examples:
    pr=case(l,m,f,flags=flags,cap=cap);run(pr,detail=False)
if __name__=='__main__':runs()
