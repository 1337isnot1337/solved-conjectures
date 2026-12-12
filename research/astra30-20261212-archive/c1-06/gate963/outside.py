def score(S):
 m=len(S)
 w=sum(S[-(m//2):])-sum(S[:m//2]);return S[m//2]-w,S[(m-1)//2]+w,w
def gen(S,d):
 l,u,w=score(S)
 if d==0:
    yield S,l,u,w
 else:
    yield from gen((l-1,)+S,d-1)
    yield from gen(S+(u+1,),d-1)
for k in range(2,14):
 arr=list(gen((0,1),k-2))
 a=min(arr,key=lambda v:v[0][-1]-v[0][0])
 print(k,a[0],a[0][-1]-a[0][0],min(w for s,l,u,w in arr),min(u-s[0]for s,l,u,w in arr))
