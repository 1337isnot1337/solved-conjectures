from p3 import *
E=C+path(0,7,10,8,2)+path(4,9,10);n=11;pairs=covers(E,n);a=next(forms(n,E));R=chain(n,E)
PS=[mask(x|{p+q-i for p,q in a if i in (p,q)}) for i,x in enumerate(R[2])]
p=dict()
for i,j in pairs:p.setdefault(i,set()).add(j)
name=lambda x:''.join('0123456789A'[v] for v in elem(x))
def count(z):
 Ln=[v for v in p[PS[3]] if v&20==20];Rn=[v for v in p[PS[9]] if v&1040==1040]
 print(z,len(p),'L',list(map(name,Ln)),'R',list(map(name,Rn)))
 w=[(f,g,h,j) for f in Ln for j in Rn for g in p[f] if g&8 for h in p[g]&p[j] if h&512]
 print(len(w))
 if z:
  for a in w[:5]:print(*map(name,a))
 return w
def extend(p):
 bad={x for x,B in p.items() if any(not any(j in p[PS[i]] and j&mask(R[1][i])==mask(R[1][i]) for j in B) for i in elem(x))}
 return {x:B-bad for x,B in p.items() if x not in bad}
if __name__=='__main__':
 for z in range(8):
  count(z);q=extend(p)
  if q==p:break
  p=q

