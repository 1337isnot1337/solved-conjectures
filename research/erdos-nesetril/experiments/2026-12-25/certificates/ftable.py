from fractions import Fraction as F
T=[[],[0,0],[0]*3,[-1,0,1,2],[-2,0,1,2,4],[-1,-1,F(1,2),F(8,3),F(25,6),F(25,6)],[-1,0,0,2,4,4,5]]
for r in range(1,7):
 print(r,min(T[r][a]+T[r][b] for a in range(r+1) for b in range(r+1) if a+b>=r))
 for s in range(1,7):
  for a in range(r+1):
   for b in range(s+1):
    c=max(a,b);p=r-a;t=s-b
    if c+max(p,t)>6:continue
    if t*T[r][a]+p*T[s][b]>(a+b)*(c-1):print('fail',r,s,a,b,c)
