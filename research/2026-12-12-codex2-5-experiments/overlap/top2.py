from opt import *
from math import prod
def smooth(T,s,J):
 y=num(1)
 X=[]
 for n,row in enumerate(T):
    X.append([x*y for x in row])
    y=y*(n+s)/(n+s+J)
 return X
for a,b,c in [(1,1,3),(1,1,4),(1,1,6),(1,1,12),(1,2,3),(2,1,3),(2,2,4),(1,7,4),(5,1,4),(1,1,33),(7,2,9)]:
 K,N=map(int,sys.argv[1:])
 Y,Z=grid(a,b,c,K,N,True)
 d=a+b+c
 for j,T in [(0,Y[1:]),(c-1,Z[-1])]:
    s=1+num(c+2)/d
    for J in [1,2,3,5,11,70]:
        err=fail(smooth(T,s,J))
        if err=='ok':break
    print((a,b,c),j,float(s),J,err,flush=True)
