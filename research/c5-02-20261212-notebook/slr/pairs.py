from swapt import *
import itertools
def opts(N,d):
 js=([3,4,5,6,7,8,9,10,11,12] if d==N else [3,4,5,6,7,8,9,10] if d==N-1 else [3,4,5,6] if d>=N-3 else [3,4])
 for j in js:
  if d*j%2==0:yield j
def doubles(N,T,r):
 b=mv(N,T,2,r)
 for i in range(0,4):
  for k in range(i+1,7):
   q=N-i;d=N-k
   if 2*q not in b or 2*d not in b or q in (64,80) or d in (64,80):continue
   if i>=1 and k>=4:continue
   for j,u in itertools.product(opts(N,q),opts(N,d)):
    if q*j==d*u:continue
    w=b.copy()
    for h,l in ((q,j),(d,u)):
     del w[2*h]
     w[h*l]=(.5*(l%2)+.25/(N+.0001),r)
    yield f'{q}x{j}_{d}x{u}',w
if __name__=='__main__':
 for N in [69,70,86,87,71,72,73,88,74,75,76,77,78,79,89,90,91,92,93,94,95,63,62,61,60,59]:
  T='M' if N<80 else 'V'
  for r in (.7,):
   for x,w in doubles(N,T,r):run(f'{N}{T}_{x}',N,w,bud=160)
