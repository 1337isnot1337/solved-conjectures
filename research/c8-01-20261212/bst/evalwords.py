from canon import *
@cache
def valid(w,mode='halve'):
 k=len(w)
 if k<3:return k<2 or abs(w[0]-w[1])==1
 if max(w)-min(w)+1!=k or len(set(w))!=k:return False
 if k%2==0:
  j=k//2
  if not(abs(w[j-1]-w[j]) or j>1):return False
  return valid(w[:j],mode) and valid(w[j:],mode) and abs(w[0]-w[j])<=k
 if mode=='right' or mode=='halve':
  if k%2:
   b=min(w);p={v:i for i,v in enumerate(w)}
   # rightmost removable cell = local max of time under the orientation
   ind=max(v for v in w if p.get(v-1,-1)<p[v]>p.get(v+1,-1))
   if abs(w[-1]-b) in (0,k-1) and w[-1]==ind:
    return valid(w[:-1],mode)
   if w[-1]!=ind:return False
   return valid(tuple(v for v in w if v<ind),mode) and valid(tuple(v for v in w if v>ind),mode) and w[:ind-b]==tuple(v for v in w if v<ind)
def famdy(w,m=100):
 if not w:return ((),)
 return tuple((a,)+b for a in range(min(m,len(w)),0,-1) if valid(w[:a]) for b in famdy(w[a:],a))
def check(n,fun=famdy):
 nf={};bad=Counter();ct=Counter();sign=(1,)*n
 for w,l in words(n):
  f=fun(w)
  if f not in nf:
   nf[f]=[(nu,k) for nu in reversed(parts(n)) if (k:=sum(chi(nu,m) for m in f))<0]
   if nf[f]:
    if sum(bad.values())<1:print('bad',w,l,f[:10],nf[f][:3])
    bad.update(nu for nu,k in nf[f])
  ct[l]+=((n,) in f)
 print(n,len(nf),sum(bad.values()),bad.most_common(2),sum(ct.values()),flush=True)
if __name__=='__main__':
 for n in range(2,12): check(n)
