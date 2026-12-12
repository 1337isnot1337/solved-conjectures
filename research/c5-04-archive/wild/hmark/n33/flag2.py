from frame import *
from math import prod
from functools import cache
from collections import defaultdict

shape={'I':(12,),'B':(3,9),'Y':(6,6),'G':(3,4,5)}
def choices(n,k):
 return comb(n,k)if 0<=k<=n else 0

def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def ways(a,v):
 return prod(choices(x,y)for x,y in zip(a,v))

@cache
def parts(a,r):
 if len(a)==1:return ((r,),)if 0<=r<=a[0]else ()
 return tuple((j,*w)for j in range(max(0,r-sum(a[1:])),min(a[0],r)+1) for w in parts(a[1:],r-j))
@cache
def tables(a,b):
 if len(b)==1:return (tuple((x,)for x in a),)
 return tuple(tuple((i,*q)for i,q in zip(c,s))for c in parts(a,b[0]) for s in tables(sub(a,c),b[1:]))
def tr(C):return tuple(zip(*C))
def weight(a,b,C): # distribution of contingency table
 z=F(1);n=sum(a)
 for row in tr(C):
  h=sum(row)
  z*=F(ways(a,row),comb(n,h));a=sub(a,row);n-=h
 return z

# Harmonic product of counting indicators conditioned on labelled flags, for a common r-set
@cache
def intersect(C,k):
 a=tuple(map(sum,C));b=tuple(map(sum,tr(C)))
 d=defaultdict(int)
 for tup in product(*(range(v+1)for row in C for v in row)):
  if sum(tup)!=k:continue
  u=tuple(sum(tup[i*len(b):(i+1)*len(b)])for i in range(len(a)))
  v=tuple(sum(tup[i::len(b)])for i in range(len(b)))
  d[u,v]+=prod(ways(row,tup[i*len(b):(i+1)*len(b)])for i,row in enumerate(C))
 return [(u,v,w/comb(12,k)) for (u,v),w in d.items()]
@cache
def extend(a,v,q):
 if v==q:return 1.
 return ways(sub(a,v),sub(q,v))/comb(12-sum(v),sum(q)-sum(v))
@cache
def harmon(C,r,x,y):
 a=tuple(map(sum,C));b=tuple(map(sum,tr(C)))
 v=[]
 for k in range(r+1):
  p=sum(w*extend(a,i,x)*extend(b,j,y) for i,j,w in intersect(C,k))
  for t,z in enumerate(v):
   p-=z*comb(k,t)*comb(12-r,t)/(comb(r,t)*comb(12-k,t))
  v.append(p*comb(r,k)*comb(12-k,k)/comb(12-r,k))
 return 0. if abs(v[-1])<1.e-12 else v[-1]

def joint(md):
 f=md.levels[12];p=f.p
 m=f.moment; a=f.avg(B); Y=(6,'B'); y=f.avg(Y)
 g=variable('parity')
 typ={'I':I,'B':B,'Y':Y}
 def xy(tag,t):
  if tag=='Y':t=min(t,sub(shape['G'],t))
  return variable('place',tag,t)
 @cache
 def cell(i,j,C):
  if i!='G'and j=='G':return cell(j,i,tr(C))
  w=weight(shape[i],shape[j],C)
  if i!='G':
   return w*m(typ[i],typ[j],C[0][0]if i!='I'and j!='I'else 0)
  if j=='I':return g
  if j=='G':return variable('GG',min(C,tr(C)))
  return w*xy(j,tr(C)[0])
 def gram(r):
  keys=[]
  for tag,b in shape.items():
   if tag=='I':
    if not r:keys.append((tag,(0,)))
    continue
   if tag=='Y' and r%2:continue
   keys.extend((tag,(*v,0))for v in parts(b[:-1],r))
  @cache
  def entry(i,j):
   k,x=i;h,y1=j
   z=Form()
   for C in tables(shape[k],shape[h]):
    q=harmon(C,r,x,y1)
    if q:z=z+q*cell(k,h,C)
   return z
  if keys:
   md.psd(('mixed',r),table(keys,entry),[10**min(r,4)]*len(keys))
 for r in range(7):gram(r)
 sizes=shape['G']
 for tag in ('B','Y'):
  for t in parts(sizes,shape[tag][0]):
   q=xy(tag,t)
   md.ge(q,g-q)
 for j in range(4):
  for tag,h,i in [('B',3,B),('Y',6,Y)]:
   z=sum((F(ways(sizes[1:],v),comb(9,h-j))*xy(tag,(j,*v))for v in parts(sizes[1:],h-j)),Form())
   bound=f.avg(i)-m(B,i,j)
   md.ge(bound-z,z+p-a-g-bound)
 md.eq(xy('B',(3,0,0)))
 # exact good row F, compare marks X,Y
 def col(q):return (0,q,3-q)
 for q in range(4):
  x=xy('B',col(q));b=xy('Y',(3,q,3-q))
  if q%2:md.eq(x,b)
  else:md.ge(x+b-g)
 mu=lambda fun:sum((F(ways(sizes,col(q)),84)*fun(q) for q in range(4)),Form())
 X=mu(lambda q:xy('B',col(q)))
 Z=mu(lambda q:xy('Y',(3,q,3-q)))
 c=md.levels[9]
 rem=c.p-g
 subx=a-m(B,B,0)-X;suby=y-m(B,Y,3)-Z;subb=c.avg(B)-F(40,84)*g
 md.ge(subb-subx,subb-suby,subx+suby-subb)
 flgpair(md,xy,cell)
 # Distribution of another parity row given this one.
 for t in parts(sizes,3):
  gg=Form();lst=[]
  for s in parts(sub(sizes,t),4):
   C=tr((t,s,sub(sub(sizes,t),s)))
   q=cell('G','G',C)*F(220,ways(sizes,t))
   gg=gg+q
   md.ge(q)
   lst.append((s,q))
  md.ge(g-xy('B',t)-gg)
  if t==(3,0,0):
   for s,q in lst:md.eq(q-(g if s==(0,4,0)else Form()))
  # Any triple disjoint from the other row. Y(T'+A), a(A) cover its parity bit.
  dom=sub(sizes,t)
  for u in parts(dom,3):
   yes=Form()
   for s,q in lst:
    f0=sum(ways(s,z)*ways(sub(dom,s),sub(u,z))for k in (0,2)for z in parts(s,k))
    yes=yes+q*F(f0,ways(dom,u))
   v=xy('B',u);w=xy('Y',add(t,u))
   md.ge(v+w-yes, g-gg+yes-v,g-gg+yes-w)
 for j in range(4):
  bar=Form()
  for t in parts(sizes[1:],3-j):
   t=(j,*t)
   for s in parts(sub(sizes,t),4):
    bar+=cell('G','G',tr((t,s,sub(sub(sizes,t),s))))
  pp=F(comb(3,j)*comb(9,3-j),220)
  gg=bar/pp if False else F(1,pp)*bar
  ab=sum((F(ways(sizes,(j,*v)),220)*xy('B',(j,*v))for v in parts(sizes[1:],3-j)),Form())*F(1,pp)
  md.ge(gg,p-2*a+m(B,B,j)-2*(g-ab)+gg)

def flgpair(md,xy,cell):
 from split import X,Y
 g=variable('parity')
 sizes=shape['G']
 # A disjoint from T, u indicates A, t the second root, w=A intersect T'.
 main=(3,0,0)
 def sets(u):
  return u[1]%2==0
 @cache
 def coord(C,A,tag):
  # C 3x3 table, A subtable. T first row, T' first column.
  # x(A) shared if disjoint both. y(T+A) shared if T' fully inside or outside.
  if tag=='x':
   return variable('a_FF',*min((C,A),(tr(C),tr(A))))
  tc=(C[0],A[1],A[2])
  s=tr(tc)
  if sum(s[0])==0:
   s=tuple(sub(p,q)for p,q in zip(tr(C),s))
  if sum(s[0])==3:
   alt=((0,0,0),s[1],s[2])
   return variable('y_FF',*min((C,A),(tr(C),alt)))
  return variable('y_FF',C,A)
 @cache
 def xv(t,u,w):return variable('aP',*min((t,u),(u,t)),w)
 @cache
 def yv(t,u,w):return variable('yP',t,u,w)
 totals=defaultdict(Form)
 known=defaultdict(Form)
 for t in parts(sizes,3):
  w0=F(220,ways(sizes,t))
  gp=Form()
  dom=sub(sizes,t)
  for s in parts(dom,4):
   C=tr((t,s,sub(dom,s)))
   z=cell('G','G',C)
   gp+=w0*z
   if not t[0] and ((t[1]-s[0])%2 or (t[1]%2==0 and (C[1][2] or C[2][1]))):
    md.eq(z)
    continue
   for j in range(4):
    for u in parts(sizes,3):
     if u[0] or not sets(u):continue
     for w in parts(t,j):
      if not ways(u,w)or not ways(dom,sub(u,w)):continue
      for k in range(4-j):
       for v in parts(s,k):
        l=sub(sub(u,w),v)
        coef=ways(s,v)*ways(sub(dom,s),l)
        if not coef:continue
        A=tr((w,v,l))
        x=coord(C,A,'x')
        y=coord(C,A,'y')
        md.ge(z-x,z-y,x+y-z)
        if j==3 or j==0 and k%2:md.eq(x)
        if not j and not t[0]:
         if t[1]%2 and k%2==0:md.eq(y)
         if not t[1]%2 and k%2:md.eq(z) # agreement when root cut is bad
        if t[0]+j==3 and (sum(C[0][1:2])+k)%2:md.eq(y)
        prob=w0*F(coef,ways(dom,sub(u,w)))
        totals[t,u,w,'x']+=prob*x
        totals[t,u,w,'y']+=prob*y
  known[t]=gp
 xx=defaultdict(Form)
 for t in parts(sizes,3):
  dom=sub(sizes,t)
  gp=known[t]
  at=xy('B',t);zero=g-gp-at
  for u in parts(sizes,3):
   if u[0]:continue
   au=xy('B',u);yu=xy('Y',add(main,u))
   for j in range(4):
    for w in parts(t,j):
     if not ways(u,w)or not ways(dom,sub(u,w)):continue
     x1=xv(t,u,w);y1=yv(t,u,w)
     if not sets(u):
      md.eq(x1,y1)
      continue
     md.ge(at-x1,at-y1,x1+y1-at)
     x0=au-totals[t,u,w,'x']-x1;y0=yu-totals[t,u,w,'y']-y1
     md.ge(zero-x0,zero-y0,x0+y0-zero)
     if t==u==w:md.eq(at-x1)
     if t==main:md.eq(x1,y1)
     if t[0]==0:
      wt=F(ways(sizes,t)*ways(t,w)*ways(dom,sub(u,w)),84*comb(3,j)*comb(6,3-j))
      xx[(j,'x')]+=wt*x1
      xx[(j,'y')]+=wt*y1
      xx[(j,'XB')]+=wt*at
      xx[(j,'YB')]+=wt*xy('Y',add(main,t))
      xx[(j,'BB')]+=wt*g*int(sets(t))
 c=md.levels[9]
 mu=lambda tag:sum((F(ways(sizes,u),84)*xy(tag,u if tag=='B'else add(main,u))for u in parts(sizes,3)if not u[0]),Form())
 # Compare the residual arm probabilities
 @cache
 def ar(i,j,l):
  if i>j:i,j=j,i
  if i==B and j==B:return c.moment(B,B,l)
  return variable('arm',9,i,j,l)
 @cache
 def diff(i,j,l):
  if i>j:i,j=j,i
  if i==I:
   if j==I:return c.p-g
   if j==B:return c.avg(B)-F(40,84)*g
   return variable('arm',9,I,j,0)-mu('B'if j==X else 'Y')
  if i==j==Y:return Form()
  sym={(X,X):'x',(X,Y):'y',(B,X):'XB',(B,Y):'YB',(B,B):'BB'}
  return ar(i,j,l)-xx[l,sym[i,j]]
 for r in range(4):
  keys=[B,X]+([I]if not r else [])
  md.mat(9,r,'nonPar',keys,lambda i,j:integrated(9,r,i,j,diff))
  for i in [field(X),field(B)-field(X),field(I)-field(B)]:
   for j in [field(X),field(B)-field(X),field(I)-field(B),field(Y)]:md.ge(bilinear(diff,i,j,r))

