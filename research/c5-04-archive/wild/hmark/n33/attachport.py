from frame import *
from pfull import branches,load
from priceport import star
from collections import defaultdict
def select(state,t,cap):
 cells={(0,0,0):1}
 blocked=Counter(n for n,b in t)
 options=[]; taken=[]
 for n,b in t:options.append((*n,b))
 for v,c in (Counter(state)-blocked).items():options.extend([(*v,0)]*c)
 for v,j,z,r in options:
  d=cells.copy()
  for (a,e,l),c in cells.items():
   if a+v<=cap:
    k=(a+v,e+j,l+r)
    d[k]=d.get(k,0)+c
  cells=d
 return cells
def buildport(md,top=9):
 D=load(33)
 for h in range(6,top+1,3):
  f=md.levels[h]
  fields=[i for i in f.fields if i[1]in('U','E','M')]
  cap=max(i[0]for i in fields)
  t=(33-h)//3;N=comb(h,3)
  x=lambda s:variable('flow',h,s)
  tags={(1,0,1):h,(2,0,0):comb(h,2)}
  md.eq(sum(map(x,D[h]))-33*f.p)
  for r,c in tags.items():md.eq(sum(s.count(r)*x(s)for s in D[h])-c*f.p)
  def coeff(L,i,r):
   a,k=i
   return sum(w*L.get((a,j,r),0)for j,w in terms(t,i))
  at={i:Form()for i in fields}
  for s,w in D[h].items():
   v=x(s);md.ge(v,w*one-v)
   z=select(s,(),cap)
   for i in fields:at[i]+=coeff(z,i,0)*v
  for i in fields:md.eq(at[i]-comb(h,i[0])*f.avg(i))
  if h==6:continue
  g=md.levels[h-3]
  arc=defaultdict(list)
  tab={(i,r):Form()for i in fields for r in range(4)}
  special=defaultdict(list)
  for s in D[h]:
   for mark,y,w in branches(s):
    if not y:continue
    key=('variable','pass',h,s,mark)
    v=Form({key:1})
    md.ge(v,F(w,N)*x(s)-v)
    arc[y,star(mark)].append(v)
    if ((2,0,0),2) in mark:special['edge'].append(v)
    if ((1,0,1),1) in mark:special['root'].append(v)
    z=select(s,mark,cap)
    for (i,r),row in tab.items():
     c=coeff(z,i,r)
     if c:row[key]=c
  for vals in special.values():md.eq(sum(vals)-3*g.p)
  for y in D[h-3]:
   for r,a in Counter(y).items():
    if r[1]:md.eq(sum(arc[y,r])-F(a*r[1],t+1)*variable('flow',h-3,y))
  for (i,r),row in tab.items():
   d=comb(3,r)*comb(h-3,i[0]-r)
   md.eq(F(1,d)*row-f.avg(i)+f.moment(i,B,r))

