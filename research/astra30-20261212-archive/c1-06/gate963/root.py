from itertools import combinations
def size(x,a):
    s=0;l=0
    for y in sorted(abs(z-a) for z in x):
        if y>s:s+=y;l+=1
    return l
for k in (2,3,4,5):
 n=2**k+1;f=False
 for M in range(n-1,n+14):
    for T in combinations(range(1,M),n-2):
        x=(0,)+T+(M,)
        if all(size(x,a)<=k for a in x):
            print('bad',k,x,flush=True);f=True; break
    if f or M>=n+2:break
 print(k,M,flush=True)
