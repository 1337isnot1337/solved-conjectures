import math
def solve(q,r,limit=60000,odd=0):
    N=q//2
    full=sum(1<<(i-1) for i in range(1,N+1) if not odd or i%2)
    target=2**(r-1)
    if full.bit_count()<target:return None,0
    units=[i for i in range(1,N+1) if math.gcd(i,q)==1]
    order=sorted(range(1,N+1),key=lambda j:(j.bit_count(),j))
    def cube(S,B=(),T=1,C=1,start=0):
        if len(B)==r:return B
        for h in range(start,len(order)):
            x=order[h]
            if S>>(x-1)&1 and not (C>>x&1):
                up=T<<x;down=(T>>x)|((T<<(q-x))&((1<<q)-1))
                Z=T|(up>>q)|(up&((1<<q)-1));V=C|((C<<x|C<<(q-x))&((1<<q)-1))|C>>x|C>>(q-x)
                t=cube(S,B+(x,),Z,V,h+1)
                if t:return t
        return ()
    def iso(S):
        return min(sum(1<<(min(i*u%q,-i*u%q)-1) for i in range(1,N+1) if S>>(i-1)&1) for u in units)
    seen=set()
    def visit(S):
        if S.bit_count()<target:return False
        if len(seen)>limit:raise OverflowError()
        if full.bit_count()-S.bit_count()<3:
            S=full ^ iso(full^S)
        if S in seen:return False
        seen.add(S)
        c=cube(S)
        if not c:return [i for i in range(1,N+1) if S>>(i-1)&1]
        for x in c:
            ans=visit(S^(1<<(x-1)))
            if ans:return ans
        return False
    try:return visit(full),len(seen)
    except OverflowError:return 'limit',len(seen)
if __name__=='__main__':
 for r in range(3,9):
    for q in range(2**r,2**r+11):
        ans,vis=solve(q,r,1200)
        print(r,q,ans,vis,flush=True)
