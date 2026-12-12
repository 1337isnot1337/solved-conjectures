from l import *
import itertools as it,functools
@functools.cache
def cf(x,y,s,p):
 t=0
 for j in range(s+1):
  t+=math.comb(y,p)*math.comb(y-p,j)*(2**j)*math.comb(x,s-j) if y>=p+j else 0
 return t
def splitrows(cls,nv):
 d=[(x,y) for x in range(11) for y in range(11-x)]
 values=[(u,v,h) for u,v in it.combinations_with_replacement(d,2)for h in range(2)]
 eq=[]
 for a,b,c,e,g,*r in read('poly'):
  if (a,b)>(c,e):continue
  D=sum(r[1::2])
  row=Counter()
  for i,w in zip(r[::2],r[1::2]):row[i]=-2*w
  def term(u,v):
   return cf(*u,a,b)*cf(*v,c,e)
  for j,(u,v,h) in enumerate(values):
   if h<g:continue
   row[nv+j]=term(u,v)+term(v,u)
  eq.append(({i:w/(2*D) for i,w in row.items()if w},0))
 # number of ways a partition has specified statuses u1,u2 on two paired opposing splits of one distinguished half-cut
 for s,t in it.combinations_with_replacement(range(3),2):
  for g in range(2):
   row=Counter()
   for j,(d,ms) in enumerate(cls):
    for i in range(4,7):
     if ms>>i&1!=g:continue
     c1=((ms&1)!=0)+((ms>>(i-3)&1)!=0)
     c2=(ms&15).bit_count()-c1
     if tuple(sorted([c1,c2]))==(s,t):row[N+j]-=1/3
   def term(u,v):
    def cc(x):return [10-sum(x),*x]
    return cc(u)[s]*cc(v)[t]
   for j,(u,v,h) in enumerate(values):
    if h!=g:continue
    r=term(u,v)+(term(v,u) if s!=t else 0)
    if r:row[nv+j]=r/100
   eq.append((row,0))
 return eq,values
