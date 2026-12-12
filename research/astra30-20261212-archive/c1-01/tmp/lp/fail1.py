from hstrong import *
ls=np.loadtxt('fscanout')
for ty,flags in [(1,'qdpncba'),(0,'qdpncba'),(0,'qdpncmbsaevu')]:
 good=[]
 for row in ls[::max(1,len(ls)//180)]:
  z=row[:3]; l,m,f=z
  r,m,L,k,T,cl,cu=par0(*z);d=2*m-1
  if 3*L*L<4*d:continue
  C2=(L-np.sqrt(L*L-4*d/3))/2
  eq,ub=hs3(*z,ty=ty,cap=1,flags=flags)
  c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,2 if T>k+1.e-9 and cl>(2/3-m)/2 else int(T>k+1.e-9))
  g=np.choose(c,[0.,k,T])
  ub['acut']=V*(1/3+C2-U[A]);ub['ccut']=V*(C2-U[0])
  ub['cutc']=et*(1/3+C2-(g*V[A])*(c!=2))
  ub['Acut2']=V[A]*(g-k)-(1-k/T)*(U[A]-1/3-C2)
  if lp((eq,ub)).status!=2:good.append(row)
 print(ty,flags,len(good),np.round(np.array(good)[:3],6),flush=True)
 ls=np.array(good)
 if len(ls)==0:break
