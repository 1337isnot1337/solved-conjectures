from math import gcd
for m in range(4,21,2):
 q=2**m;n=q+1;valids=[]
 for k in range(1,m):
  if gcd(2**(k*2)-1,n)!=1 or gcd(k,m)<=1:continue
  e=2**k;r=(e+1)*pow(e-1,-1,n)%n
  if r%2:r=n-r
  valids.append((k,r,format(r,f'0{m}b')))
 print(m,valids)
