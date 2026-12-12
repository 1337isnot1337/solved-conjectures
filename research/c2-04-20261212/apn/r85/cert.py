s=open('recip.py').read().replace('if not all(options):continue','''if g!=ok[0]:continue
  print('first',g)
  print('orbit',[powfor(m,g,k)for k in range(n)])
  for mult,first,opts in sorted((len(ops),tr,ops) for tr,ops in zip(nonzero[g],options)):
   if mult>1:break
   x,h=opts[0]
   u,l=data(x,h)
   block=next((b for b in nonzero[g] if all(i!=x and not (u>>i)&1 for i in b)),None)
   print('witness',first,x,h,block)
   if block is not None:break
  continue''')
def powfor(m,x,k):
 for i in range(k):x=m[x][x]
 return x
exec(s)
