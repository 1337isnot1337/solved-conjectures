import sys
sys.path.insert(0,'../../src/research/wild-number-complete-graphs')
from anchor import *
from math import comb
def profile(name,cc):
 d,e=cuts(cc)
 sums=lambda v:sum(x*y for x,y in v.items())
 # number of forbidden triple pairs in each six-set
 H={sum(1<<i for i in v)for v in combinations(POINTS,6)}
 pt={v:[] for v in H}
 for a,b in combinations(d,2):
  if not a&b:
   pt[a|b].append(a)
 local={}
 for w in H:
  h=sum(z&w==z for z in d);q=len(pt[w]);local[w]=(h,q,10-h+q)
 outside={w:[0,0] for w in H}
 for w,(x,y,t) in local.items():
  v=FULL^w
  for q in d:
   if q&v==q:
    a=outside[v^q]
    a[0]+=y
 for w,(x,y,t) in local.items():
  v=FULL^w
  s=sum(q&v==q for q in d)
  u=sum(len(pt[v^q]) for q in [sum(1<<i for i in y)for y in combinations([j for j in POINTS if (1<<j)&v],3)])
  assert outside[w][0]%3==0
  w9=280-10*s+u-outside[w][0]//3
  outside[w]=[w9,s,u,outside[w][0]//3]
 R=sum(t*outside[w][0]for w,(x,y,t)in local.items())//10
 EY=sum(local[w][2]*outside[w][0]for w in e)
 D=sum(local[w][2]*local[v][2] for w,v in combinations(e,2)if not w&v and FULL^w^v not in d)
 sc=[0]*5
 for a,r in anchors(cc):
  for i,v in enumerate(r):sc[i]+=v
 A=sum(comb(j,2)*n for j,n in enumerate(sc))
 print(name,'x,y',len(d),len(e),'R',R,'EY',EY,'A,D',A,D,'D gain',R-EY+.6*D,'A gain',R-EY+A*.3,'L',score(sc)/60)
 print('means',tuple(round(u/len(e),4)for u in map(sum,zip(*(local[t]+tuple(outside[t]) for t in e)))))
if __name__=='__main__':
 for s,c in examples():profile(s,c)

