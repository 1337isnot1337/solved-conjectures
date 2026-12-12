from altprobe import *
import itertools
def one(N,r=.65):
 T='M' if N<80 else 'V'
 b=mv(N,T,2,r)
 K,D=warn(N)
 def fix(q,j):
  if q*j%2!=0 or 2*q not in b or q*j in b:return
  if q in (64,80):return
  c=b.copy()
  del c[2*q]
  c[q*j]=(.5*(j%2)+.25/(N+.0001),r)
  return c
 for dx,j in [(0,6),(0,5),(0,4),(1,7),(0,7),(1,4),(0,3),(1,6),(0,8),(1,5),(2,3),(2,4),(2,5),(3,4),(4,4),(0,10),(0,12)]:
  c=fix(N-dx,j)
  if not c:continue
  for d in [N,N-1,N-2,N-3,N-4,K]+D+[K-d for d in D]+[d-K//2 for d in D]:
   if d>0 and 2*d in c and 2*d in b:
    yield T+str(dx)+'x'+str(j),c,2*d
if __name__=='__main__':
 import sys,os
 for N in map(int,sys.argv[1:]):
  for k,b,v in one(N,float(os.getenv('RADIUS','.62'))):
   pack(N,k,b,v,220)

