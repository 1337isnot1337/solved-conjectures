from hc import *
def show(z,ty=0,**kw):
 l,m,f=z;par=par0(*z);print('params',np.round(z,5),np.round(par,5))
 r,m,L,k,T,cl,cu=par
 res=lp(hs3(*z,ty=ty,**kw))
 if res.status:
  print(res.status);return
 c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,2 if cl>(2/3-m)/2 else 1)
 g=np.choose(c,[0.,k,T])
 X=res.x
 print('tri',np.round(et@X,5))
 print('p,nu,color,mean,prod',np.round(np.array([V@X,V@(X*g),V@(X*(c==0)),V@(X*(c==2)),V@(X*x),V@(X*U[0]),V@(X*U[A])]).T,5))
if __name__=='__main__':
 for z in np.loadtxt('surv0-qdpncmbsaevu.txt'):show(z,flags='qdpncmbsaevu',cap=1)
