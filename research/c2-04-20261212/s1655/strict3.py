from prices3 import *
def testweights(w,factor=7,show=0):
 labels=[e for e,n in zip(E,w) for _ in range(n)]
 res=[]
 for line in open('rays.txt'):
  z=tuple(map(int,line.split()))
  d,c=D(z)
  a=[[d[e] if e==f else factor*c[E.index(e)][E.index(f)][0] for f in labels] for e in labels]
  m,s=hungarian(a); gap=m-2*factor*sum(d[e] for e in labels)
  if gap>=0:
   names=Counter(tuple(sorted([E.index(labels[i]),E.index(labels[j])])) for i,j in enumerate(s))
   res.append((gap,rays.index(canon(z)),''.join(map(str,z)),dict(names)))
 if show:
  print('weights',w,Counter((g,i) for g,i,z,p in res));print(sorted(res,reverse=True)[:show])
 return sorted(res,reverse=True)
if __name__=='__main__':
 for x,y in ((2,1),(1,1),(3,4),(4,3),(3,5),(1,2),(1,0)):
  testweights([x]*6+[y]*3,show=1)
