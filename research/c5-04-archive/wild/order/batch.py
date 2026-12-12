from runfit import *
from classic import unmodified
from time import monotonic

def handle(w,box,path,proxy,budget=32,dep=0):
 l,r,d,e,x,y=box
 q=114*l-28050
 e=min(e,8925+3*(1275-l)//2,(y-(q+9)//10)//10,(2*y-q)//11)
 d=max(d,(x-(114*r-28050)+9)//10)
 if d>e:return
 x0,y0=limits(l,r,d,e)
 x=max(x,x0);y=min(y,y0)
 if y<x:return
 box=(l,r,d,e,x,y)
 key=' '.join(map(str,box))
 if path.exists() and any(row.startswith(key+' ') for row in path.read_text().splitlines()): return
 k=unmodified(*box,w,verbose=0,save=1)
 if proxy:
  highest=min(r,1275-max(0,(2*(d-8925)+2)//3))
  xp=max(x,limits(highest,highest,d,d)[0])
  if xp<=min(y,limits(highest,highest,d,d)[1]):
   p=probe(w,highest,d,xp)
   status=f'corner {(p-k)/UNIT:.4f}' if p<k else None
  else:status=None
 else:status=None
 if not status:status=verifyrow(w,box,k,budget)
 if type(status)==tuple:
  with path.open('a')as dst:print(*box,k,*status,file=dst)
  log('pass',key,round((status[0]-k)/UNIT,6),status[1:])
  return
 log('split',key,status)
 if (l==r and d==e and x==y) or dep>=11:
  with path.with_suffix('.fail').open('a')as dst:print(*box,k,status,file=dst)
  return
 widths=[(r-l)*2000,(e-d)*10,y-x];a=widths.index(max(widths))
 mid=(box[2*a]+box[2*a+1])//2
 left=list(box);right=list(box);left[2*a+1]=mid;right[a*2]=mid+1
 for child in (left,right):handle(w,child,path,False,budget,dep+1)
def slices(l,r,w,loose=0):
 path=w/'direct'
 D=8925+3*(1275-l)//2
 limitsD=[0,1600,3800,6400,D+1] if not loose else [0,3000,6500,D+1]
 for i,(d,ee) in enumerate(zip(limitsD,limitsD[1:])):
  e=ee-1
  x,y=limits(l,r,d,e)
  b1=(14500,21500,29000,38000)[i]
  if loose: b1=(25000,38000,45000)[i]
  m=x+b1
  X=[x,m,m+24000,y+1] if i<2 and not loose else [x,m,y+1]
  for a,b in zip(X,X[1:]):
   handle(w,(l,r,d,e,a,b-1),path,False)
 log('closed band',l,r,loose)
if __name__=='__main__':
 for arg in sys.argv[1:]:
  low,high,width,loose=map(int,arg.split('-'))
  w=fitdir(low,high)
  for l in range(low,high+1,width):slices(l,min(l+width-1,high),w,loose)

