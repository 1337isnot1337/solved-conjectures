def star(A,n,verbose=False):
 p=[]
 for x in A:
    j=A.index(x);r=0;b=[]
    for y in sorted(set(abs(t-x) for t in A)):
        if y>r:b.append(y); r+=y
    if len(b)>n:
        if not verbose:return True
        p.append((x,b))
 return p
for k in range(3,9):
 n=2**k+1;found=False
 for a in range(1,n//2+1):
    for m in range(2,7):
     for o in range(1,m+2):
        h=n-2*a-1;b=list(range(-(a-1)*m-o,1-o,m))
        A=b+list(range(h+1))+[h-x for x in b[::-1]]
        if not star(A,k):
            print('bad',k,a,m,o,A,flush=True);found=True; break
     if found:break
    if found:break
 print(k,found,flush=True)
