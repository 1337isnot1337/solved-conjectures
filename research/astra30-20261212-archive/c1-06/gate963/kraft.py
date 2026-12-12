from itertools import combinations
def ks(A):
 k=[]
 for p in A:
    s=0;b=0
    for d in sorted(abs(y-p) for y in A):
        if d>s:s+=d;b+=1
    k.append(b)
 return sum(2.**-b for b in k),k
for n in range(2,13):
 best=0;cnt=0
 for A in combinations(range(1,18),n-1):
    X=(0,)+A
    z,h=ks(X)
    if z>best:best=z;Y=X;H=h
    if z>1:break
    cnt+=z==1
 print(n,best,cnt,Y,H,flush=True)
