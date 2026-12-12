from analysis3 import *
def D(z):
 d=dict(zip(V,z));d.update({(y,x):v for (x,y),v in d.items()});d.update({(x,x):0 for x in range(5)})
 def costs(e,f):
  a,h=e;c,g=f
  x=d[a,c]+d[h,g];y=d[a,g]+d[h,c]
  return min(x,y),y-x
 return d, [[costs(e,f) for f in E] for e in E]
def P(z):
 d,c=D(z)
 n=len(labels)
 a=[[c[E.index(e)][E.index(f)][0] for f in labels] for e in labels]
 m,s=hungarian(a)
 w=[0]*n
 for _ in range(n):
  for t in range(n):
   for j in range(n):
    w[t]=max(w[t],w[j]+a[s[j]][t]-a[s[j]][j])
 h=[a[s[j]][j]-w[j] for j in range(n)]
 r=[h[s.index(i)]+w[i] for i in range(n)]
 p=[r[labels.index(e)] for e in E]
 assert sum(x*y for x,y in zip(W,p))==m
 for i,j in I.combinations_with_replacement(range(9),2): assert p[i]+p[j]>=2*c[i][j][0]
 return p
if __name__=='__main__':
 for k in (5,13,14,15,16):
  z=rays[k]; p=P(z); d,c=D(z)
  print(k,z,p)
  for i in range(9):
   print(i, ' '.join(str(j)+('+' if g>0 else '-' if g<0 else '=')+str(abs(g)) for j,(v,g) in enumerate(c[i]) if j>=i and p[i]+p[j]==2*v))
