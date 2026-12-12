import itertools as it
def star(A,p):
 x=0;b=[]
 for d in sorted(abs(y%(2*p)-p) for y in A):
    if d>x:x+=d;b.append(d)
 return b
def check(A,k):
 return not any(len(star(A,p))>k for p in A)
for k in range(1,6):
 n=2**k+1;f=False
 for Q in range(n,n+12):
    for S in it.combinations(range(Q-1),n-1):
        A=[2*x+1 for x in S+(Q-1,)]
        if check(A,k):
            print('bad',k,A,[star(A,p) for p in A],flush=True);f=True;break
    if f or Q>n+5:break
 print(k,Q,flush=True)
