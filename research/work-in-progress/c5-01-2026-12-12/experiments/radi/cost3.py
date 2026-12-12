import numpy as np
def grid():
 for r in [.79,.80,.81,.82,.83,.84,.85,.86,.87,.88,.9,.91,.92,.93,.94]:
  d=1-r
  t=np.arange(.005,10,.01)*np.sqrt(r/d)
  S=t**2
  w=np.exp(-S/2*d/r)*.01*np.sqrt(2/np.pi)
  c=np.arange(.001,1,.002)[:,None]
  L=c*S[None,:]
  theta=np.minimum(np.minimum(S*.231,np.sqrt(S*L)/3),np.pi)
  A=np.minimum(1,-np.cos((2*np.pi+theta)/3)**3)
  vs=L*(1-c)
  X=np.exp(-L/4)
  cost=(X*(A+vs)).max(axis=0)
  mask=(1+r)*np.exp(-r/2)-1
  cost=np.where(S<.5,-(1-2*S)*(1-S/2),cost);p1=cost@w*np.sqrt(d)/2;p2=.60*d**1.5/(1-d)*np.sqrt(2)
  print(round(r,3),round(mask,4),round(cost@w,4),round(p1,5),round(p2,4),round(mask-p1-p2,4))
if __name__=='__main__':grid()
