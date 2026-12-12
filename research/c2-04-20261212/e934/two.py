def choices(m):
 a=1<<m; vals=[(1<<(2*m-2-r))-(1<<r) for r in range(m)]
 def go(n=15,L=(a-1)*(a-14),r=0,f=()):
  if L==0: yield f+(0,)*(m-1-r)+(n,);return
  if r>=m-1 or n*vals[r]<L or L%(1<<r):return
  for k in range(0,min(n,L//vals[r])+1):yield from go(n-k,L-k*vals[r],r+1,f+(k,))
 return list(go())
for m in range(5,19):
 c=choices(m);print(m,len(c),c[:3])
