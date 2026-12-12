from tube import *
def variants(N,T,r,lim,js=(3,4,5,6,8,10)):
 x=mv(N,T,2,r)
 for d in range(N,N-lim,-1):
  if 2*d not in x or 2*d in [128,160,80,64,16,8,48,60,24,12]: continue
  for j in js:
   if (j%2 and d%2) or j*d in x:continue
   y=x.copy()
   a=y.pop(2*d)[0]*(N+.0001)
   y[d*j]=(.5*(j%2)+max(-.5,min(.5,a))/(N+.0001),r)
   yield d,j,y
if __name__=='__main__':
 for N in [69,70,71,72,73,85,86,87,88,74,75,76,77,78,79,89,90,91,92,93,94,95,63,62,61,60,59]:
  for T in ('M','V'):
   if T=='V'and N<80 or T=='M'and N>=80:continue
   for r in (.68,):
    for d,j,b in variants(N,T,r,20,(3,4,5,6,7,8,9,10,12)):
     run(f'{N}{T}_{d}x{j}_{int(r*100)}',N,b,bud=100)
