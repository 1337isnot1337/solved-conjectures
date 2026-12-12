from pairs import *
from small_components import distinct_interval
def Hcap(n,m,r,u):
 L,R=distinct_interval(n,1,n,comb(n,2),m,u)
 y=base/f's{n}_{r}_{m}'/f'root-{u}.txt'
 return max(int(l.split()[2])/1e8 for l in y.read_text().splitlines()if L<=int(l.split()[0])<=R and int(l.split()[1])<=int(l.split()[2]))
if __name__=='__main__':
 for m in (666,530,333):
  n=37;t=(n-7)//3
  caps=[1.]+[Hcap(n,m,0,j*3)for j in range(1,t+1)]
  print('raw',m,[round(x,3)for x in caps])
  for l in (0,1,2):
   print('cost',m,l,round(pair(n,l,m,caps,m==666),6),round(pair(n,l,m,[(1-m/comb(n,3))**j for j in range(t+1)]),6),flush=True)
