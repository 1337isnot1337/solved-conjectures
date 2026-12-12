import itertools as I
from collections import Counter
def hungarian(a):
 n=len(a)
 u=[0]*(n+1);v=[0]*(n+1);p=[0]*(n+1);way=[0]*(n+1)
 for i in range(1,n+1):
  p[0]=i;j0=0
  minv=[10**9]*(n+1);used=[False]*(n+1)
  while True:
   used[j0]=True;i0=p[j0];delta=10**9;j1=0
   for j in range(1,n+1):
    if used[j]:continue
    cur=-a[i0-1][j-1]-u[i0]-v[j]
    if cur<minv[j]:minv[j]=cur;way[j]=j0
    if minv[j]<delta:delta=minv[j]; j1=j
   for j in range(n+1):
    if used[j]:u[p[j]]+=delta;v[j]-=delta
    else:minv[j]-=delta
   j0=j1
   if p[j0]==0:break
  while j0:
   j1=way[j0];p[j0]=p[j1];j0=j1
 return v[0],[i-1 for i in p[1:]]
V=list(I.combinations(range(5),2))
E=V[1:]
W=[2]*6+[1]*3
labels=[e for i,e in enumerate(E) for k in range(W[i])]
def canon(z):
 d=dict(zip(V,z))
 return min(tuple(d[tuple(sorted([p[u],p[v]]))] for u,v in V) for P in I.permutations(range(2)) for Q in I.permutations(range(2,5)) for p in [P+Q])
rays=sorted(set(canon(list(map(int,s.split()))) for s in open('rays.txt')))
def power(z,k,b=21,typ=0):
 d=dict(zip(V,z));d.update({(y,x):v for (x,y),v in d.items()});d.update({(x,x):0 for x in range(5)})
 def costs(e,f):
  a,h=e;c,g=f
  x,y=sorted([d[a,c]+d[h,g],d[a,g]+d[h,c]])
  if typ==1 and not set(e)&set(f):return b*x
  if typ==2 and not set(e)&set(f) and e[0]<2 and f[0]<2:return b*x
  return b*x+k*(y-x)
 mat=[[costs(e,f) for e in labels] for f in labels]
 v,p=hungarian(mat)
 assert v==sum(mat[j][i] for j,i in enumerate(p))
 return v-2*b*sum(d[e] for e in labels),sorted((E.index(labels[j]),E.index(labels[i])) for j,i in enumerate(p))
if __name__=='__main__':
 for i,z in enumerate(rays):
  vs=[power(z,k,b,typ) for k,b,typ in [(0,1,0),(4,21,0),(4,21,1),(1,3,1),(1,3,0)]]
  print(i,''.join(map(str,z)),[x for x,_ in vs],''.join(str(x)+str(y)+' ' for x,y in vs[1][1]) if vs[1][0]>0 else '')
