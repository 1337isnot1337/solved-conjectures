from hc import *
from h1scan import sample
from scan_H import cond
def passes(z):
 l,m,f=z;d=2*m-1
 r,m,L,k,T,cl,cu=par0(*z)
 return cl<=cu+1e-9 and (m-r)*T+1e-10>=(m-L)/3 and T>=k and L<=k*r and (1-L-k*(1-r))>=(1-k/T)*cl and cl*(2+k/T)<=L+k*(1-r) and r<m-(m-L)*cl/T
if __name__=='__main__':
 ls=[spec[:3]for spec in sample(1900)if passes(spec[:3])]
 print('trials',len(ls),flush=True)
 for ty,flags in [(1,'qdpncba'),(1,'qdpncmbsaevu'),(0,'qdpncmbsa'),(0,'qdpncmbsaevu')]:
  surv=[z for z in ls if lp(hs3(*z,ty=ty,flags=flags)).status!=2]
  print(ty,flags,len(surv),np.round(surv[:8],6),flush=True)
  np.savetxt('surv%d-%s.txt'%(ty,flags),surv)
  if ty==1:ls=surv
