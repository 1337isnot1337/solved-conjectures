from exact import *
from itertools import combinations, combinations_with_replacement as cwr, product
from collections import defaultdict,Counter
from scipy.sparse import coo_matrix,csr_matrix,vstack,eye
from scipy.optimize import linprog
def regions(H,n=1,typ=0):
 if typ==6:return [(-1,-1),(-1,0),(0,0),(0,1),(1,1),(1,H),(H,H)]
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
def vertices(L,H,lo,hi,mask,vl,vh,opens):
 # L unused. Position variables x[0:3], sum H; root z.
 xx=[i for i in range(3) if mask[i]]
 yy=[i for i in range(3) if mask[(i+1)%3]and mask[(i+2)%3]]
 e=1.e-10
 def bounds(z,shrink=0.):
  lower=[max(lo[i]+shrink*opens[i],z if i in yy else -1000.) for i in range(3)]
  upper=[min(hi[i]-shrink*opens[i],H+1-z if i in xx else 1000.)for i in range(3)]
  return lower,upper
 def good(l,u):
  return all(x<=y+e for x,y in zip(l,u)) and sum(l)<=H+e and sum(u)>=H-e
 if not good(*bounds(vl+1.e-7*opens[-1],1.e-7)):return ()
 # combinations of the affine endpoints tight in a vertex of the polytope
 cand={vl,vh}
 eqs=[]
 for i in range(3):
  rows=[(lo[i],0),(hi[i],0)]
  if i in xx: rows.append((H+1,-1))
  if i in yy: rows.append((0.,1))
  for (a,b),(c,d) in combinations(rows,2):
   if b!=d:cand.add((c-a)/(b-d))
  eqs.append(set(rows))
 for (a,b),(c,d),(e0,f) in product(*eqs):
  if b+d+f: cand.add((H-a-c-e0)/(b+d+f))
 out=set()
 for z in sorted(cand):
  if not vl-e<=z<=vh+e:continue
  l,u=bounds(z)
  if not good(l,u):continue
  for i in range(3):
   j=(i+1)%3;k=(i+2)%3
   for a,b in product((l[j],u[j]),(l[k],u[k])):
    x=H-a-b
    if not l[i]-e<=x<=u[i]+e:continue
    vec=[0.]*3;vec[i],vec[j],vec[k]=x,a,b
    # Keep only vertices, not points on edges.
    at_root=abs(z-vl)<e or abs(z-vh)<e
    slopes=[];extra=False
    for o,h in enumerate(vec):
     ss=set()
     if abs(h-lo[o])<e or abs(h-hi[o])<e:ss.add(0)
     if o in yy and abs(h-z)<e:ss.add(1)
     if o in xx and abs(h-(H+1-z))<e:ss.add(-1)
     if len(ss)>1:extra=True
     if ss:slopes.append(next(iter(ss)))
    if not at_root and not extra and (len(slopes)<3 or sum(slopes)==0):continue
    if any(lo[o]==lo[o+1] and hi[o]==hi[o+1] and mask[o]==mask[o+1] and vec[o]>vec[o+1]+e for o in (0,1)):continue
    out.add((round(z,12),tuple(round(u0,12)for u0 in vec)))
 return sorted(out)
def bins(H=H,s=S,r=r,b=b,T=T,la=la,alpha=1/3,typ=6,n=1,flags='cmrfdt',tz=None,omit=(),bins=None,cap=True,sub=True,extra=True,ax=None):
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
  if H>1+eps and alpha>=1/3-1.e-10 and A not in t: continue
  if 0 in t and A not in t:continue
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
     if j==2 and v!=0 and 'F' in flags:
      if v==A and H>1+eps and 2*(tz*T if tz is not None else F-1)>alpha+1/3-M+eps:continue
      if any(w and bins[i][0]+bins[v][0]>=H+1-eps for w,i in zip(mask,t)):continue
     if j==0 and v!=0 and 'F' in flags:
      # any q(v)+q(position) strictly below 2t requires positive edge, w may be <1 only at product lambda^2
      if any(not w and bins[i][1]+bins[v][1]<-eps for w,i in zip(mask,t)):continue
     if 0 in t and ((j==2 and mask[t.index(0)])or(j==0 and not mask[t.index(0)])):continue
     def op(x,y):return x<y and ('X' in flags or x==-1 or y==H)
     opened=[op(x,y) for x,y in zip(lo,hi)]+[op(*bins[v])]
     for root,labels in vertices(-1,H,lo,hi,mask,vl,vh,opened):
      d=q0+root*s
      col=len(rec);rec.append((v,t,mask,j,g,root))
      add(('p',),1,rhs=1)
      add(('price',),g,rhs=1)
      add(('z',),-(v==0),True,-(2*r-1))
      if tz is not None:add(('vZ',),int(v==0)-tz)
      if 2*M>F+eps:add(('A',),int(v==A),True,1-r)
      if H>1+eps and tz is not None:
       # ensure A and P into top Z limited p. Assume xA>2*eps for cap
       vs=T/la; xZ=tz*(la+T)/(1+la); z0=(la*(2*r-1)+F-1)/(1+la)
       ainc=sum(w for i,w in zip(t,mask)if i==A)
       pinc=sum(w for i,w in zip(t,mask)if bins[i]==(1,1))
       iv=1 if bins[v]==(1,1) else 0
       if cap==1:
        cover=int(v==A)+iv*ainc/(3*alpha)
        cover1=(la+g)*cover/(1+la)
        ep=tz-2*r+1
        if 2*T*tz>alpha+1/3-M+eps and T>k+eps:
         ep=min(ep,(F-1-T*(2*r-1))/(T-k))
        add(('cover',),cover,True,1-r+ep)
        add(('coverZ',),int(v==A),True,1-r+ep-T*tz/k)
        add(('coverx',),cover1,True,1-(la*r+M)/(1+la)+(xZ-z0))
       elif cap==2:
        add(('small',),int(v==A)*(la+g)/(1+la),True,2*(xZ-z0))
       if ax is not None:
        add(('ax',),int(v==A)-ax)
        add(('avx',t),int(v==A)-ax)
       if extra:
        add(('visp',),-iv*ainc/(3*alpha),True,-max(0,1-(T*tz-F+1)/alpha)*T*tz/k)
        add(('binp',),-iv*int(j<2)*g,True,-T*tz)
        add(('bina',),-int(v==A and j<2)*g,True,-T*tz)
      add(('q',v,j),sum(mask)-3*d)
      if H<1+eps:
       # Let ev be expected number of A positions seen by root in A; total edge mass >0 
       delta=2*M-1; e=2*r-1
       posA=t.count(A)/3; posZ=t.count(0)/3
       add(('azsum',),-posA-posZ,True,-(1/3+2*delta))
       # minimum price for A, non-isolated have ratio<=k
       add(('azprice',),(g-k)*int(v==A)-(1-k/T)*(posZ-delta),True)
       # all A if high prices ruled out
       if delta>2/3-M+eps and v==A and j==2:add(('allcheap',),1,True)
       if cap==1:
        add(('h1pcap',),int(v==A)-posZ/T,True,1-r-e)
        add(('h1xcap',),int(v==A)*(la+g)-posZ*(1+la/T),True,1+la-la*r-M-delta-la*e)
        add(('h1tcap',),int(v==A)*(T-g),True,T*(1-r)+M-1+delta-T*e)
       elif cap==2:
        for lb,coef in [(delta,0),(M-1/3+delta,1)]:
         add(('h1big',coef),-posZ*(1+la/T+coef*(1+T/la)),True,-(delta+la*e+(1+T/la)*lb))
       elif cap==3:
        add(('h1big',0),-posZ,True,-(2/3-M)/2)
      
      if 'Q' in flags:
       for j0,xt in enumerate(sorted(set([bins[v][0],sum(bins[v])/2,bins[v][1]]))):
        add(('second',v,j,j0),3*s*(2*xt*root-xt*xt)-root*(sum(mask)-3*q0),True)
       left,right=bins[v]; add(('sec',v,j),root*(sum(mask)-3*q0)-3*s*((left+right)*root-left*right),True)
      if 'A' in flags:add(('amaxroot',v,j),root*(t.count(A)-3*alpha))
      if alpha is not None:add(('a',v,j),t.count(A)-3*alpha)
      if 'z' in flags and tz is not None:
       add(('Zinc',v,j),t.count(0)-3*T*tz)
       add(('Zlabel',v,j),root*(t.count(0)-3*T*tz))
       add(('Zroot',t),int(v==0)-tz)
      if 'w' in flags:
       # tv=0 color cheap implies w_Z=1, tv=T miss
       if v==0:add(('zw',t),sum(mask)-3*L) if False else None
       if (j==2 or j==0) and (0 in t):pass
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
       label=labels[l];di=q0+s*label
       if ax is not None:
        add(('apm',i),label*(int(v==A)-ax))
       if 'D' in flags:
        add(('dp',t,i),w-r)
        add(('dn',t,i),g*w-di)
        if 'z' in flags and tz is not None:add(('zzlab',t,i),label*(int(v==0)-tz))
        if 'C' in flags:
         for j0 in (0,2):add(('ct',t,i,j0),label*(int(j==j0)-co[j0]))
       if 'M' in flags:
        add(('meas',i),label)
        add(('meas',v),-g*root)
       if 'R' in flags:
        add(('rcenter',i),w*label-r*label)
        add(('pricesym',i,v),g*root);add(('pricesym',v,i),-g*label)
        add(('weightsym',i,v),g*w*root);add(('weightsym',v,i),-g*w*label)
       if 'a' in flags:add(('conditionalA',i),label*g*(int(v==A)-alpha))
       if 'd' in flags:
        reps=t.count(i)
        add(('r',t,i),w-r)
        if lo[l]==hi[l]:
         add(('d',t,i),g*w-(q0+lo[l]*s))
        else:
         add(('dlo',t,i),q0+lo[l]*s-w*g,True)
         add(('dhi',t,i),w*g-q0-hi[l]*s,True)
       elif 'D' not in flags:add(('rv',i),w-r)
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
  result=linprog(c,A_eq=E,b_eq=f,A_ub=G,b_ub=h,options={'threads':1,'maxiter':14500,'dual_feasibility_tolerance':1.e-8,'primal_feasibility_tolerance':1.e-8},method=solver)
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
 for ty in (4,3,2,0,6):
  for al in [1/3,.3]:
   print('try',ty,al,flush=True)
   prob=bins(typ=ty,flags='xcrfsQADCMRa'+('X' if ty==6 else ''),alpha=al)
   run(prob,detail=(ty in (4,0)))

