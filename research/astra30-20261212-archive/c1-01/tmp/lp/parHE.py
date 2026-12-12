from hc import *
def vals(z,cap=0,ty=1):
 l,m,f=z;e=2*(.5-u)/l
 rt=par0(l,m,f);r,m,L,k,T,cl,cu=rt;d=2*m-1;v=T/l
 C1=1/3+2*d-L;C2=.5*(L-np.sqrt(max(L**2-4*d/3,0))) if L*L>=4*d/3 else 1.
 # beta lower f from L
 a0=1/3+2*d
 cn=np.linspace(cl,cu,200); b0=a0-cn
 ep=np.maximum(d,m-1/3+d-cn)+np.maximum(0,2*cn-L)
 beta=np.maximum(2*cn,np.where(cn>=C1,b0,(3*cn+b0+np.sqrt(np.maximum((3*cn-b0)**2+8*cn*(C1-cn),0)))/2))
 gam=np.maximum(2*cn,2*d+2*(m-1/3)-cn)
 beta=np.where((beta-b0)*(3*cn-beta)>2*cn*(L-b0)+1.e-9,(3*cn+b0+np.sqrt(np.maximum((3*cn-b0)**2+8*cn*(C1-cn),0)))/2,beta)
 beta=np.maximum(beta,b0+np.maximum(0,4*cn-2*L))
 # p cap and X cap. alpha>=beta.
 tight=np.minimum(k*(1-r+cn/T-e),(T*(1-r)+m-1+d-T*e)/(T/k-1))
 small=(1+v)*ep-((1+1/v)*cn-d-l*e)
 beta=np.where(beta<=1/3+cn+1e-9,beta,5.)
 small=np.where(beta>1.,1,small)
 return np.column_stack([cn,beta,ep,tight,small,gam])
def amt(z,show=False):
 l,m,f=z
 tab=vals(z)
 r,m,L,k,T,cl,cu=par0(*z);u0=m-1/3;d=2*m-1
 # C low bound, high bound. if actual C<C1, must near high beta.
 sel=tab[(tab[:,1]<=tab[:,3])|(tab[:,4]<=0)]
 if show:
  print('spec',np.round(z,5),'par',np.round(par0(*z),5))
  print('range',np.round(np.column_stack((np.min(sel,axis=0),np.max(sel,axis=0))),4).T if len(sel)else 'impossible')
 return sel
if __name__=='__main__':
 for z in test+np.loadtxt('surv0-qdpncmbsaevu.txt').tolist():amt(z,True)
