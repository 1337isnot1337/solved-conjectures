from exact import *
from itertools import combinations, combinations_with_replacement as cwr, product
from collections import defaultdict,Counter
from scipy.sparse import coo_matrix,csr_matrix,vstack,eye
from scipy.optimize import linprog
def regions(H,n=1,typ=0):
 if typ==0:
  return [(-1,-1),(-1,0),(0,1),(1,H),(H,H)]
 if typ==1:return [(-1,-1),(-1,0),(0,0),(0,1),(1,1),(1,(H+1)/2),((H+1)/2,H),(H,H)]
 if typ==2:return [(-1,-1),(-1,1),(1,H),(H,H)]
 if typ==3:return [(v,v)for v in grid(H,n=n)]
 if typ==4:return [(v,v)for v in [-1,0,1,H]]
 if typ==5:
  pts=np.linspace(-1,1,2*n+1).tolist()+np.linspace(1,H,n+1).tolist()[1:]
  return [(-1,-1)]+list(zip(pts,pts[1:]))+[(H,H)]
def allowed(H,lo,hi,mask):
 bound=H
 each=[i for i in range(3)if mask[i]]
 both=[i for i in range(3)if mask[(i+1)%3] and mask[(i+2)%3]]
 for i in each:bound=min(bound,H+1-lo[i])
 for i in both:bound=min(bound,hi[i])
 if len(each)==3:bound=min(bound,(H+1)/2)
 for n in range(1,len(each)+1):
  for sub in combinations(each,n):
   bound=min(bound,H+1+(sum(hi[j] for j in range(3) if j not in sub)-H)/n)
 for n in range(1,len(both)+1):
  for sub in combinations(both,n):
   bound=min(bound,(H-sum(lo[j]for j in range(3)if j not in sub))/n)
 return bound
def bins(H=H,s=S,r=r,b=b,T=T,la=la,alpha=1/3,typ=0,n=1,flags='cmrfdt',tz=None,omit=(),bins=None):
 if bins is None:bins=regions(H,n,typ)
 q0=b-H*s/3
 L=q0-s;M=q0+H*s;F=3*b-L;eps=1e-9
 k=la*la/T
 colors=[0,k,T]
 co=[r-L/k,None,(1-L-k*(1-r))/(T-k)]
 co[1]=1-co[0]-co[2]
 N=len(bins);I=range(N);A=N-1
 eq=defaultdict(Counter);ub=defaultdict(Counter);rec=[];const={}
 def add(name,val,ineq=False,rhs=0.):
  if abs(val)>1e-11 and name[0] not in omit:
   (ub if ineq else eq)[name][col]+=val
   if rhs!=0:const[name]=rhs
 nt=0
 for t in cwr(I,3):
  lo=[bins[i][0] for i in t];hi=[bins[i][1] for i in t]
  if sum(lo)>H+eps or sum(hi)<H-eps: continue
  if all(L0==x or i==0 for L0,x,i in zip(lo,hi,t)):pass
  if alpha>=1/3-1.e-10 and A not in t: continue
  if 'x' in flags:
   # physical exact endpoint restrictions: non-singleton bins exclude +/- global endpoints
   if abs(sum(lo)-H)<eps and any(abs(lo[j]+1)<eps and t[j]!=0 for j in range(3)):continue
   if abs(sum(hi)-H)<eps and any(abs(hi[j]-H)<eps and t[j]!=A for j in range(3)):continue
  nt+=1
  for mask in product(range(2),repeat=3):
   if any(t[i]==t[i+1]and mask[i]>mask[i+1]for i in (0,1)):continue
   bound=allowed(H,lo,hi,mask)
   for v in I:
    vl,vh=bins[v];vh=min(vh,bound)
    if vl>vh+eps:continue
    if v==0 and 0 in t and mask[t.index(0)] and T>la+eps:continue
    if 'x' in flags and vl==-1 and v!=0 and vh<=-1+eps:continue
    for j,g in enumerate(colors):
     if v==0 and j!=2:continue
     if 0 in t and ((j==2 and mask[t.index(0)])or(j==0 and not mask[t.index(0)])):continue
     for root in ([vl]if vh-vl<eps else [vl,vh]):
      d=q0+root*s
      col=len(rec);rec.append((v,t,mask,j,g,root))
      add(('p',),1,rhs=1)
      add(('price',),g,rhs=1)
      add(('z',),-(v==0),True,-(2*r-1))
      if tz is not None:add(('vZ',),int(v==0)-tz)
      if 2*M>F+eps:add(('A',),int(v==A),True,1-r)
      add(('q',v,j),sum(mask)-3*d)
      if alpha is not None:add(('a',v,j),t.count(A)-3*alpha)
      if 'z' in flags and tz is not None:add(('Zinc',v,j),t.count(0)-3*T*tz)
      if 'm' in flags:add(('tm',t),g-1)
      if 'r' in flags:add(('rr',t),d-r)
      if 'f' in flags:add(('nf',t),g*(d-b))
      if 's' in flags:add(('ta',t),g*((v==A)-alpha))
      if 'c' in flags:
       for j0 in (0,2):add(('color',t,j0),int(j==j0)-co[j0])
      if 't' in flags:add(('d sum',t),g*sum(mask)-3*b)
      if 'y' in flags:
       for j0 in (0,2):add(('priceavg',t,j0),d*(int(j==j0)-co[j0]))
      add(('mp',v),-3*g)
      for l,(i,w) in enumerate(zip(t,mask)):
       add(('mp',i),1)
       if 'o' in flags:
        add(('meanp',i),d-r)
        add(('meann',i),g*(d-b))
       if v!=i:
        for flag,w1 in [('pair',1),('edge',w)]:
         add((flag,min(v,i),max(v,i)),w1*g*(1 if i>v else -1))
       if 'd' in flags:
        reps=t.count(i)
        add(('r',t,i),w-r)
        if lo[l]==hi[l]:
         add(('d',t,i),g*w-(q0+lo[l]*s))
        else:
         add(('dlo',t,i),q0+lo[l]*s-w*g,True)
         add(('dhi',t,i),w*g-q0-hi[l]*s,True)
       else:add(('rv',i),w-r)
 def mat(rows):
  names=list(rows)
  i,j,x=zip(*[(u,w,y)for u,key in enumerate(names) for w,y in rows[key].items() if abs(y)>1e-11])
  return coo_matrix((x,(i,j)),shape=(len(rows),len(rec))).tocsr(),np.array([const.get(k,0.)for k in names]),names
 return mat(eq),mat(ub),rec,bins
def run(prob,detail=False,objective=None,solver='highs'):
 (E,f,e),(G,h,g),rec,bn=prob
 n=len(rec)
 c=np.array([objective(*row)for row in rec]) if objective else np.zeros(n)
 if solver=='cl':
  import clarabel
  A=vstack([E,G,-eye(n)],format='csc')
  z=np.r_[f,h,np.zeros(n)]
  opts=clarabel.DefaultSettings();opts.verbose=False;opts.max_threads=1;opts.tol_feas=1e-9;opts.tol_gap_abs=1e-9
  cones=[clarabel.ZeroConeT(len(f)),clarabel.NonnegativeConeT(n+len(h))]
  result=clarabel.DefaultSolver(csr_matrix((n,n)).tocsc(),c,A,z,cones,opts).solve()
  X=np.array(result.x);res=max(abs(E@X-f).max(),(G@X-h).max(),-X.min())
  print(n,len(f),len(h),result.status,round(res,8),round(result.solve_time,2),flush=True)
  if res>1e-6:return result
 else:
  result=linprog(c,A_eq=E,b_eq=f,A_ub=G,b_ub=h,options={'threads':1,'maxiter':6000,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8},method=solver)
  print(n,len(f),len(h),result.status,result.nit,flush=True)
  if result.status:return result
  X=result.x
 if detail:
  stat=np.zeros((len(bn),6))
  for v,(i,t,m,j,g,x) in zip(X,rec):
   stat[i,0]+=v;stat[i,1]+=v*g;stat[i,2+j]+=v;stat[i,5]+=v*x
  print(np.round(stat,5),flush=True)
 return result
if __name__=='__main__':
 for ty in (4,3,2,0,1):
  for al in [1/3,.3]:
   print('try',ty,al,flush=True)
   prob=bins(typ=ty,flags='xcmrfdts',alpha=al)
   run(prob,detail=(ty in (4,0)))

