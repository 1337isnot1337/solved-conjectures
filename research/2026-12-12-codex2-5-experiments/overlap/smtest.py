from opt import *
from math import prod
def smooth(T,s,J):
 y=num(1)
 X=[]
 for n,row in enumerate(T):
    X.append([x*y for x in row])
    y=y*(n+s)/(n+s+J)
 return X
for a,b,c in [(1,1,3),(1,1,4),(1,1,8),(1,1,18),(1,1,50),(2,1,5),(1,4,5),(2,3,6),(4,7,4)]:
 K,N=map(int,sys.argv[1:]);Y,Z=grid(a,b,c,K,N+1,True);d=a+b+c
 T=Z[c-1][1:]
 for s in [1+num(2)/d,1+num(c+2)/d]:
    res=[]
    for J in [0,1,2,4,10,50]:
        err=fail(smooth(T,s,J))
        if err=='ok':break
        res.append(err[:3])
    print((a,b,c),float(s),J,err,res,flush=True)
