exec(open('regular.py').read().split('for gap in')[0])
Z=[]
U=[]
for n in range(1,253):
 for d in range(max(0,(2*n//5)-1),n):
  val=n*balanced(n,d)
  if val>=1:Z.append((F(d,n),n,d,val))
  elif d*17>7*n:U.append((val,n,d))
print(sorted(Z,reverse=True)[:8], max(U))
