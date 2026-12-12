from hc import *
def rel(z,ty=0,cap=1,flags='qdpncmbsaevu',weak=('q','dp','dn','color'),strict=True):
 a=par0(*z)
 eq,ub=hs3(*z,ty=ty,flags=flags,cap=cap)
 r,m,L,k,T,cl,cu=a;d=2*m-1
 if strict:
  c,A,et,F,V,U,w,x,cnt,obs,lab,pair,edge=data3(ty,2 if T>k+1e-9 and cl>(2/3-m)/2 else int(T>k+1.e-9))
  # add lower bound alpha for C<C1 branch
  C1=1/3+2*d-L
  ub['alt1']=V*(min(C1,cl)-U[0])
 for name in weak:
  if name not in eq:continue
  q=eq.pop(name)
  if name in ('q','dn'):ub[name]=q
  if name in ('dp','color'):ub[name]=-q
 return eq,ub
if __name__=='__main__':
 vals=test+np.loadtxt('surv0-qdpncmbsaevu.txt').tolist()
 for flags in ['qdpncmbsae']:
  for w in [(),('q',),('dp',),('dn',),('color',),('q','dn','dp'),('q','dn','dp','color')]:
   print(w,[lp(rel(z,weak=w,flags=flags)).status for z in vals],flush=True)
