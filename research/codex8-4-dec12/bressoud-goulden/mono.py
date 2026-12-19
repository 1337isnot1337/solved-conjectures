from pair import *
def fail(m,j,eta,st=1):
 b=m-1; n=m*j; c=b*n//2
 a=g(b,n)
 h=[a[c-v]-a[c-v-eta] for v in range(n+1-eta)]
 r=n-eta
 return next(((v,h[v],h[v+st]) for v in range(r//2-st+1) if h[v]>h[v+st]),None), next(((v,h[v],h[r-v]) for v in range((r+1)//2) if h[v]>h[r-v]), None)
for m in range(4,10):
 for st in [1,2]:
  for e in range(2):
   a=[];c=[]
   for j in range(2-e,64,2):
    eta=2 if m==5 and e==0 else 1
    r1,r2=fail(m,j,eta,st)
    if r1:a.append((j,r1[:1]))
    if r2:c.append((j,r2[:1]))
   print(m,st,e,a[-3:],c[-3:],flush=True)
