def choices(m):
 a=1<<m; vals=[(1<<(m-r))*3**r for r in range(m+1)]
 def go(n=15,L=a*a+14,r=0,f=()):
  if n==0:
   if not L:yield f+(0,)*(m+1-r)
   return
  if r==m:
   if L==n*vals[r]:yield f+(n,)
   return
  if L<n*vals[r] or n*vals[-1]<L or L%3**r:return
  for k in range(0,min(n,L//vals[r])+1):yield from go(n-k,L-k*vals[r],r+1,f+(k,))
 return list(go())
if __name__=='__main__':
 for m in range(5,10):print(m,choices(m)[:13])
