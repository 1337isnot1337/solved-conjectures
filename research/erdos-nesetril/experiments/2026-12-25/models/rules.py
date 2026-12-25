from profiles import *
def triangle(v,a):return any(a[v]&a[x] for x in bits(a[v]))
def weak(v,a):return not triangle(v,a)
def rk(v,a,d):return sum(d[i]==5 for i in bits(a[v]))
pr=collections.Counter()
for w,a,r,d in readfile():
 for v in d:
  if d[v]==5:pr[triangle(v,a),rk(v,a,d),tuple(sorted(j for i,j,l in profile(v,a,d)))]+=1
print(len(pr),sum(b for (t,r,p),b in pr.items()if t))
print('minimums',sorted(set((r,p[0],max(0,2-p[1])) for t,r,p in pr)))
print('weaks',sorted(set((r,p) for t,r,p in pr if p[1]<2))[:10])
print('min-max',sorted(set((r,p[-1]) for t,r,p in pr)))
