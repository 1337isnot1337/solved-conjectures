from pathlib import Path
from math import *
from functools import cache
from collections import Counter
import subprocess, os,sys
base=Path('.').resolve()
A=Path(os.environ['A'])
f=Path(os.environ['f'])
avoid=base/'../order/avoid'
def height(n,m):return m*(n-6+3*(n//2-2))-(n//2-3)*comb(n,2)
def make(n,r,m,d=0,x=None):
 if x is None:x=10*d+max((height(n,m)+9)//10,(height(n,m)-9*d+1)//2)
 w=comb(n,2)
 q=base/f's{n}_{r}_{m}';q.mkdir(exist_ok=True)
 (q/'region-prices.txt').write_text((f/'region-prices.txt').read_text().strip()+'\n'+(f/'socket-region-prices.txt').read_text())
 for u in range(r or 3,n+1,3):
  dest=q/f'root-{u}.txt'
  if not dest.exists():
   data=subprocess.check_output(list(map(str,(avoid,n,1,u,'--design',w//3,w,r))),cwd=q)
   dest.write_bytes(data)
 if r==0:
  from small_components import distinct_interval
  g={0:{0:1.}}
  for u in range(3,n+1,3):
   L,R=distinct_interval(n,1,n,w,m,u)
   g[u]={h:c*1e-8 for h,b,c in [tuple(map(int,l.split()))for l in (q/f'root-{u}.txt').read_text().splitlines()]if b<=c and L<=h<=R}
  return 0,g,g
 path=q/f'out_{d}_{x}'
 if not path.exists():
  data=subprocess.check_output(list(map(str,(base/'probe7',n,r,m,d,x))),cwd=q)
  path.write_bytes(data)
 rs={};caps={}
 for line in path.read_text().splitlines():
  size,num,short,avoidance=map(int,line.split())
  if size==0 and num!=0:p=short/1e12
  else:
   rs.setdefault(size,{})[num]=short/1e12
   caps.setdefault(size,{})[num]=avoidance/1e12
 return p,rs,caps
def df(a):return prod(range(1,a,2))
def rt(n,m,u):
 k=n//2;w=k*n
 z=u//2
 pt=lambda h:comb(z,h)/comb(k,h)
 return (((n-6)*m+w)*pt(3)+(3*m-w)*pt(2)+(u%2)*((3*m-w)*pt(2)+w*pt(1)))/n
@cache
def W(q):return factorial(3*q)//(6**q*factorial(q))
if __name__=='__main__':
 for a in sys.argv[1:]:
  n,m=map(int,a.split(','))
  for r in (7,0):
   p,R,cap=make(n,r,m)
   print(n,m,r,p,'caps',tuple(round(max(R[u].values()),3)for u in R))

