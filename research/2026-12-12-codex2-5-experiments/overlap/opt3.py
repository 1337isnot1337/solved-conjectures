from opt import *
from math import prod
def xt(T,a,b,c,off):
    den=c+a
    v=num(1); rows=[]
    for n,row in enumerate(T):
        rows.append([z*v for z in row])
        v*=prod(num(c*(n+1)+off+j) / (c*(n+1)+1+j+num(a)/den*((-j-1)%c)) for j in range(1,c+1))
    return rows
if __name__=='__main__':
 for a,b,c in [(1,1,3),(1,1,4),(1,1,8),(1,1,18),(1,1,50),(2,1,5),(1,4,5),(2,3,6),(4,7,4)]:
    K,N=map(int,sys.argv[1:]);Y,Z=grid(a,b,c,K,N+1,True);d=a+b+c
    T=Z[c-1][1:]
    print((a,b,c),*[fail(xt(T,a,b,c,off))for off in [1,num(2*c)/d-1,0,-1]],flush=True)
