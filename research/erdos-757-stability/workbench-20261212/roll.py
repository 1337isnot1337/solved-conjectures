from stats import *
out=Counter()
samples={}
for n,t,H,I,K,A,C in L:
 if A or any(len(k)>1 for k in K): continue
 m=len(H);D=frozenset().union(*K);wd=de(D)
 for P in match(C):
    slots={x:sum(y in wd or y in P for e in H if x in e for y in e)for x in I}
    if max(slots.values())<5:continue
    p=3*n+2*m-11*t
    z=len(set(de(H))-set(wd)-set(I)-set(de(C)))
    obs=(n,m,p,tuple(sorted(slots.values())),len(D),len(C),z)
    out[obs]+=1
    samples.setdefault(obs,(I,D,C,H))
for obs,nc in sorted(out.items()):
 if obs[2]>1:continue
 print(obs,nc)
 I,D,C,H=samples[obs]; print(I,show(D),show(C),show(H-C-D))
