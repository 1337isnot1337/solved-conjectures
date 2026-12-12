from exact import *
for n in [1,2,3,4]:
 f=grid(H,n=n)
 print('Grid',len(f),flush=True)
 for tweak in [0,.01,-.01]:
  pg=dict(par)
  pg['s']*=1+tweak
  pg['T']=None
  prob=mk(**pg,f=f)
  show(prob,lambda a,b,c:[(a[-1],1)],n==1 and tweak==0)
