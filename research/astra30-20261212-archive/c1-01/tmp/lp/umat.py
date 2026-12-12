from hsmall import *
from hful2 import fast_ray
from math import sqrt
from ucuts import gam,domb,calc
import time

def utemplate(H,ty=1):
 if ty==2:bn=[(-1,-1),(-1,1),(1,1),(1,H),(H,H)]
 if ty==1:bn=[(-1,-1),(-1,0),(0,0),(0,1),(1,1),(1,H),(H,H)]
 if ty==3:bn=[(-1,-1),(-1,1),(1,1),(1,H),(H,H)]
 if ty==4:bn=[(-1,-1),(-1,H),(H,H)]
 if ty==5:bn=[(-1,-1),(-1,1),(1,H),(H,H)]
 I=range(len(bn));A=len(bn)-1;P=A-2 if ty<=3 else -1; out=[]
 for t in cwr(I,3):
  if t[0]==0 and (A not in t or (P>=0 and P not in t)):continue
  if t.count(A)>1:continue
  lo,hi=zip(*(bn[v]for v in t))
  if sum(lo)>H+1.e-10 or sum(hi)<H-1.e-10:continue
  for mask in product(range(2),repeat=3):
   if any(t[i]==t[i+1]and mask[i]>mask[i+1]for i in (0,1)):continue
   for v,(l,h) in enumerate(bn):
    op=[x<y for x,y in zip(lo,hi)]+[l<h]
    if ty==5:
     op=[x<y and (x==-1 or y==H) for x,y in zip(lo,hi)]+[l<h]
    for xx,labels in vertices(-1,H,lo,hi,mask,l,h,op):
     out.append((v,t,mask,xx,tuple(labels)))
 return out,A,P

def udata(H,ty=2,cut=0):
 rec,A,P=utemplate(H,ty)
 def ok(c,v,t,mask,x,y):
  if v==0 and c!=2:return False
  if c==2:
   if v==A and cut==2:return False
   if any(z and ((i==A and v==P)or (i==P and v==A)) for i,z in zip(t,mask)):return False
   if 0 in t and mask[0] and cut>0:return False
  if 0 in t and c==0 and not mask[0]:return False
  return True
 take=[(c,i) for c in range(3) for i,z in enumerate(rec)if ok(c,*z)]
 c,i=np.array(take).T
 n=len(rec)
 v,t,ms,x,lab=map(np.array,zip(*rec));t=t.astype(int)
 I=range(A+1)
 def block(ary):
  return np.array(ary,float)[:,i]
 T=sorted(set(map(tuple,t))); et=block([np.all(t==z,axis=1) for z in T])
 mv=block([v==j for j in I])
 mt=block([(t==j).sum(1)/3 for j in I])
 inc=block([((t==j)*ms).sum(1)/3 for j in I])
 cnt=block([np.all(t==z,axis=1)*(t==j).sum(1)for z in T for j in set(z)])
 obs=block([np.all(t==z,axis=1)*((t==j)*ms).sum(1)for z in T for j in set(z)])
 lbl=block([np.all(t==z,axis=1)*((t==j)*lab).sum(1)for z in T for j in set(z)])
 pair=np.array([mv[j]*mt[h]-mv[h]*mt[j]for j,h in combinations(I,2)])
 edge=np.array([mv[j]*inc[h]-mv[h]*inc[j]for j,h in combinations(I,2)])
 return c,A,P,et,ms.sum(1)[i],mv,mt,inc,x[i],cnt,obs,lbl,pair,edge

def params(u):
 l,v,d,J,C=u[:5];h=u[5] if len(u)>=6 else gam
 e=h/l;r=(1+e)/2;T=l*v;k=l/v
 M=(1+d+J)*.5;P=M-J;L=.5-d-1.5*(gam*(1+l)+h);b=(M+P+L)/3
 a=M-1/3;t=(P+L)/2;s=(P-L)/2;H=(M-t)/s
 theta=1/3+d
 z=C/T
 cut=0 if v<=1.0000001 else 2 if 2*C+a>1/3 else 1
 B=2*C
 if H<3-1e-7:
  c0=(L-sqrt(max(0,L*L-4*d/3)))/2
  B=max(B,1/3+c0,theta)
  if L<theta:B=max(B,theta/2+C+sqrt(max(0,theta*theta+4*C*(C-L)))/2)
 cap=1-r-e+min(C,L-C)/T
 cost=T*(1-r)+M-1+d-v*h
 return locals()
def umat(p,ty=2,flags='ecfa',al=None,rec=None):
 l,v,d,J,C,h,e,r,T,k,M,P,L,b,a,t,s,H,theta,z,cut,B,cap,cost=[p[x]for x in 'l v d J C h e r T k M P L b a t s H theta z cut B cap cost'.split()]
 c,A,D,E,F,V,U,w,x,n,o,lab,pair,edge=udata(H,ty,cut) if rec is None else rec
 G=np.choose(c,[0,k,T]);q=t+s*x
 eq={};ub={}
 eq['q']=np.vstack([V*(c==j)*(F-3*q)for j in range(3)])
 eq['p']=o-r*n;eq['n']=o*G-(n*t+s*lab)
 eq['g']=E*(G-1)
 eq['m']=U-G*V
 if 'e'in flags:
  eq['edge']=edge*G;eq['pair']=pair*G
 eq['C']=E*((c==0)-(r-L/k))
 if 'f'in flags:
  eq['x']=E*(q-r);eq['mn']=E*G*(q-b)

 if 'z'in flags:eq['v0']=E*(V[0]-z);eq['Z']=V*(U[0]-C)
 else:ub['z0']=C-V[0]*G;ub['z1']=V[0]*G-C
 alu=1/3 if al==None else al
 alo=a if al==None else al
 if 'a'in flags:
  ub['am0']=V*(alo-U[A]);ub['am1']=V*(U[A]-alu)
  ub['at0']=E*(alo-G*V[A]);ub['at1']=E*(G*V[A]-alu)
  ub['an0']=V*G*(alo-U[A]);ub['an1']=V*G*(U[A]-alu)
 ub['K0']=C-(c!=2)*V[A]*G
 ub['maxp']= V[(D+1 if D>=0 else A):].sum(0)-(1-r)
 ub['maxp2']= (T-G)*V[(D+1 if D>=0 else A):].sum(0)-(T*(1-r)+M-1)
 ub['kc']=V[A]+C/k-cap
 ub['ke']=V[A]*(T-G)+(v*v-1)*C-cost
 if D>=0:
  ub['cheap']=E*(B-G*(c!=2)*(V[A]+V[D]))
  ub['P']=E*(C-G*(c!=2)*V[D])
  ub['Kp']=V[A]+(B-U[A])/k-cap
  ub['Ke']=V[A]*(T-G)+(v*v-1)*(B-U[A])-cost
  ub['Pp']=V[A]+V[D]*w[A]/alu-cap
  ub['Pe']=(T-G)*(V[A]+V[D]*w[A]/alu)-cost
  if 'd'in flags:
   # P can be inactive.
   ub['acut']=V[A]*(a-U[A]+U[0]-w[0])
   ub['acutpr']=V[A]*G*(a-U[A]+U[0]-w[0])
 if 'm' in flags:
  eq['center']=V*G*(U[0]-C)
  eq['price0']=E*(G*V[0]-C)
  eq['rootZ']=V*(x+1)*(U[0]-C)
  ub['hiK']=V*(x+1)*(U[A]-alu)
  ub['loK']=V*(x+1)*(alo-U[A])
  eq['colZ']=np.vstack([V*(c==j)*(U[0]-C)for j in (0,1,2)])
  ub['colK']=np.vstack([V*(c==j)*(alo-U[A])for j in (0,1,2)])
 if 'n'in flags:
  for j in (0,1):
   b0=E if j else 1
   ub['tilde'+str(j)]=b0*(C-G*(c!=2)*V[A])
 return eq,ub,(V,G,q)

def runu(u,ty=2,flags='ecfzam',al=None,show=False):
 p=params(u)
 eq,ub,(V,G,q)=umat(p,ty,flags,al)
 E=csr_matrix(np.vstack([np.atleast_2d(z)for z in eq.values()]));ne,n=E.shape
 R=csr_matrix(np.vstack([np.atleast_2d(z)for z in ub.values()]))
 a=linprog(np.zeros(n),A_eq=vstack([E,np.ones((1,n))]),b_eq=np.r_[np.zeros(ne),1.],A_ub=R,b_ub=np.zeros(R.shape[0]),options={'threads':1,'maxiter':1500,'time_limit':8})
 if show:
  print('result',np.round(u,4),round(p['H'],4),n,a.status,a.nit,flush=True)
  if a.status==0:
   print(np.round(np.column_stack([V@a.x,(V*G)@a.x,(V*q)@a.x]),5),flush=True)
 return a
UT=[(1.84551,1.55423,.055718,.241027,.152556),(1.36,1.001,.04946,.28360,.080054),(2.06574,1.98041,.04922,.0001,.09195),(2.12,1.85,.056,.105,.132),(1.84,2.1,.064,.09,.155),(2.,2.,.052,.11,.1),(2.3,2.5,.06,.15,.13)]
if __name__=='__main__':
 for ty in (4,2,1):
  for uu in UT:
   runu(uu,ty,show=True)

