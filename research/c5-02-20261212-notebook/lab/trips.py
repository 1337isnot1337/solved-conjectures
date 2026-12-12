from ring import *
def subforest(p):
 for t in it.product(*[[None,a]+(list(it.combinations(a,2)) if len(a)>2 else []) for a in p]):
  yield [a for a in t if a]
def gtxt(p):return ','.join(''.join('abcdefghijk'[i] for i in g) for g in p)
def signs(z):return [(5*i%11,5*(i+1)%11) for i in range(11) if z[5*i%11]==z[5*(i+1)%11]]
def testtrip(z,maxk=3):
 w=list(map(int,z))
 for k in range(5,12):
  for sub in it.combinations(range(n),k):
   for p in noncross(sub):
    T=[a for a in p if len(a)==3]
    if not T or len(T)>maxk:continue
    works=[]
    for Q in subforest(p):
     if sum(map(len,Q))<4:continue
     for t in eqs(Q):
      h=list(dict(t).items()); h=[(i if i<n else n+T.index([v for v in Q if len(v)==3][i-n]),b) for i,b in h]
      y=[b^w[i] for i,b in h if i<n]
      if len(set(y))<2:
       works.append((h,Q))
    good=[]
    for c in it.product([0,1],repeat=len(T)):
     if all(len(set((w+list(c))[i]^b for i,b in t))>1 for t,q in works):good.append(c)
    if not good:
     print('no',z,gtxt(p),[(h,gtxt(q)) for h,q in works][:8],flush=True)
     return
 print('can',z,flush=True)
if __name__=='__main__':
 testtrip('01100110010')
 testtrip('01111100000')
