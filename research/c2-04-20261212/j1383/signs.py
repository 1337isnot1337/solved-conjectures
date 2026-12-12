from rigid import *
def vertices(n,bits):
 return {(i,j):4 if bits[k] else 3 for k,(u,v) in enumerate(combinations(range(n),2)) for (i,j) in [(u,v),(v,u)]}
def unlab(n):
 pairs=list(combinations(range(n),2))
 pi=[tuple(pairs.index(tuple(sorted((p[i],p[j])))) for i,j in pairs) for p in permutations(range(n))]
 for x in product(range(2),repeat=len(pairs)):
  if x[0]:continue
  if all(tuple(x[i]^x[l[0]] for i in l)>=x for l in pi):yield x
if __name__=='__main__':
 from numer import optimize
 for n in range(4,6):
  for x in unlab(n):
   D=vertices(n,x)
   E=graph(n,D)
   kind=test(n,E,1)
   v=optimize(n,E,b=110,steps=800)[0] if kind=='ok' else 0
   print(n,''.join(map(str,x)),kind,round(v,9),flush=True)
