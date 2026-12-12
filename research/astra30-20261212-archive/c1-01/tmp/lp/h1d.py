from h1red import *
from dual6 import cert0
from scipy.sparse import vstack,csr_matrix
def patch(prob,l,m,f,strict=1):
 (E,b,e),(G,d,g),rec,bn=prob
 r=.5+(.5-u)/l;T=f*(2*m-1)/(2*r-1);L=3*(u-l*(r-u))-2*m;delta=2*m-1
 C1=1/3+2*delta-L
 C2=.5*(L-np.sqrt(L**2-4*delta/3))if L*L>=4*delta/3 else 5.
 amin=1/3+2*delta
 cv=max(delta,min(C1,C2)); du=L-delta
 def add(name,arr,b0):
  nonlocal G,d,g
  G=vstack([G,csr_matrix(np.array(arr)-b0)]);d=np.r_[d,0.];g=g+[(name,)]
 posZ=np.array([t.count(0)/3 for v,t,*_ in rec])
 posA=np.array([t.count(4)/3 for v,t,*_ in rec])
 add('new',-posZ,-cv)
 if strict:
  add('cup',posZ,du)
  add('bump',-posA-2*posZ,-(amin+max(0,C1 if C2>du else cv)))
  if cv>(2/3-m)/2: add('allcheap2',[int(v==4 and j==2)for v,t,z,j,p,x in rec],0)
  for idx in range(5):
   add('uc'+str(idx),[(cv-t.count(0)/3)*int(v==idx)for v,t,*_ in rec],0)
   add('uc2'+str(idx),[(amin-(t.count(0)+t.count(4))/3)*int(v==idx)for v,t,*_ in rec],0)
 # convert nonzero RHS
 pi=e.index(('p',))
 bnew=b.copy();bnew[pi]=0.
 return (E-csr_matrix(bnew[:,None])@E[pi],b,e),(G.tocsr()-csr_matrix(d[:,None])@E[pi],d*0,g),rec,bn
if __name__=='__main__':
 ls=[(1.60447,.53904,.62525),(1.89452,.53814,.9312),(1.73308,.53727,.6655),(1.59367,.5404,.59219),(1.8873,.53,.85),(1.6,.523,.9)]
 for l,m,f in ls:
  pr=patch(case(l,m,f,flags='xcDF',cap=0),l,m,f)
  print(l,m,f,flush=True);res=run(pr,detail=True)
  if res.status==2:cert0(pr)
