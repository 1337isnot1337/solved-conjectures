from parHB import *
def table(z):
 l,m,f=z
 r,m,L,k,T,cl,cu=par0(*z);d=2*m-1;e=2*r-1;v=T/l
 a0=1/3+d
 cn=np.linspace(d,L-d,500);b0=cn+a0/2
 beta=np.maximum(2*cn,a0+np.maximum(0,2*cn-L))
 beta=np.where(beta-(beta-cn)*(beta-a0)/cn>L+1e-10,b0+np.sqrt(np.maximum(0,b0*b0-cn*(L+a0))),beta)
 ep=np.maximum(d,m-1/3+d-cn)+np.maximum(0,2*cn-L)
 tight=np.minimum(k*(1-r+cn/T-e),(T*(1-r)+m-1+d-T*e)/(T/k-1))
 small=(1+v)*ep-((1+1/v)*cn-d-l*e)
 viable=(beta<=1/3+cn+1e-8)&(cn*(2+k/T)<=L+k*(1-r))&((T-k)*cn/T<=1-L-k*(1-r))&((small<=0)|(beta<=tight))
 return np.column_stack([cn,beta,ep,tight,small])[viable]
if __name__=='__main__':
 for z in test+np.loadtxt('surv0-qdpncmbsaevu.txt').tolist():
  tab=table(z)
  print(np.round(z,4),len(tab),np.round(np.column_stack((tab.min(0),tab.max(0))).T,4)if len(tab) else '')
