from ring import *
def letter(t):return ''.join('abcdefghijk'[i] if not b else 'ABCDEFGHIJK'[i] for i,b in t)
def tr(x):
 s=''.join(str(x>>i&1) for i in range(n))
 t=''.join(s[5*i%11] for i in range(11))
 h=''.join(str(int(a==b)) for a,b in zip(t,t[1:]+t[:1]))
 return s,t,h
def pr(x):return min(s[j:]+s[:j] for j in range(n) for s in [x,x[::-1]])
def g(P):
 return [tuple(map(lambda a: ord(a)-97,p)) for p in P.split(',')]
reps=['ai,bd,eh','ai,bd,fh','ai,be,cd,fh','aj,be,cd,fh','aj,be,cd,fi,gh']
f=0
for z in reps:
 p=g(z);print(z,[letter(t) for t in eqs(p)])
 for j in range(11):
  for r in [-1,1]:
   for t in eqs([tuple((j+r*x)%11 for x in y) for y in p]):f|=bad(t)
 good=[tr(x) for x in range(2048) if not (f>>x&1)]
 print(len(good),[pr(x) for x in sorted(set(pr(t[2]) for t in good))][:36])
print([t for t in good if t[0][0]=='0' and t[0][1]=='1'])
