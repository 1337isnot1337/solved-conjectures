from collections import Counter
for i,s in enumerate(open('audit/q66')):
 f=[int(z,16) for z in s.strip().strip('[],').split(',')]
 q=len(f)
 l=Counter(f[x]^f[y]^f[x^y]^f[0] for x in range(1,q) for y in range(x+1,q) if y<x^y)
 k=Counter()
 for x in range(1,q):
  S=set(f[x]^f[y]^f[x^y]^f[0] for y in range(q));assert len(S)*2==q
  k[next(c for c in range(1,q) if all((c&r).bit_count()%2==0 for r in S))]+=1
 print(i, sorted(Counter(k.values()).items()), sorted(Counter(l.values()).items()))
