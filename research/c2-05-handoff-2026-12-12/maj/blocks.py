from models import tour,probpart,fail
from median import prob
from random import seed
def growth(T,order,style=0):
 seen=0
 ls=[]
 for u in order:
  if style==1 and (seen>>u)&1:continue
  grp=(T[u]|(1<<u))&~seen
  while grp:
   m=grp&-grp
   ls.append(m)
   grp^=m
   seen|=m
 return ls
def meas(T,ls):
 g=[sum(ls[j:j+3])for j in range(0,len(ls),3)]
 g0={x.bit_length()-1:g[i//3]for i,x in enumerate(ls)}
 p=[]
 for i,t in enumerate(T):
  a=b=0;c=(g0[i]&t).bit_count()
  for j in g:
   if j!=g0[i]:
    k=(t&j).bit_count()
    if k==1:a+=1
    elif k==2:b+=1
    elif k==3:c+=1
  p.append((prob(a,b,c),a,b,c))
 return sum(x[0] for x in p),p
if __name__=='__main__':
 seed(777)
 for n in [12,21,30,45,60,90,144]:
  print(n,end=' ')
  for style in ['reg',0,.03,.1,.2,.5,[7,6,15,n-28]]:
   T=tour(n,style)
   v=[meas(T,ls)[0]for ls in [[1<<i for i in range(n)],growth(T,range(n)),growth(T,range(n),1)]]
   print(' '.join('%.2f'%x for x in v),end='; ')
  print(flush=True)
