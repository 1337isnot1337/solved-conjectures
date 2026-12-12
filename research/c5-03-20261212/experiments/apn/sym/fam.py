from math import isqrt
for t in range(3,500):
 for j in range(1,501,2):
  n=2*(t-1)*(j+1)+3
  if pow(2,t-2,n) in (1,n-1) and n%8==3 and all(n%d for d in range(2,isqrt(n)+1)):
   print(t,j,n,pow(2,t-2,n))
