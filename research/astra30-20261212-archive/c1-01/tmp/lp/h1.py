from bins4 import *
def eq1(la0=la,ma=.54,fr=.8,al=.28,C=.105,flags='xcrfsQADCMRaXFz',detail=False):
 r=.5+(.5-u)/la0;b=u-la0*(r-u)
 T=fr*(2*ma-1)/(2*r-1)
 s1=1.5*(ma-b)
 print('pars',np.round([la0,ma,al,C,T,s1],4),flush=True)
 if T<la0 or C<2*ma-1 or al<max(2*C,ma-1/3):print('skip');return
 prob=bins(alpha=al,tz=C/T,H=1.,s=s1,r=r,b=b,la=la0,T=T,bins=[(-1,-1),(-1,0),(0,0),(0,1),(1,1)],flags=flags)
 return run(prob,detail=detail)
if __name__=='__main__':
 for ma in [.523,.54,.56]:
  for al in [.24,.28,.35,.4]:
   eq1(ma=ma,al=al,C=2*ma-1+.014,detail=True)
