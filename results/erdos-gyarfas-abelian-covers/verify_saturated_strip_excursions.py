"""Construct arbitrary-layer ladder witnesses; supplement to written proof."""
from itertools import pairwise


def rail(c,x):
    if x==0:
        return [2*c,("L",c),("R",c),2*c+3]
    return [2*c+1,2*c+2]


def add(p,q): # q starts at the current column; take its rung if needed
    if p[-1]!=q[0]:
        assert isinstance(p[-1],int) and isinstance(q[0],int)
        assert p[-1]//2==q[0]//2
        p.append(q[0])
    p.extend(q[1:])


def cap(c,h):
    p=[2*c]
    for j in range(c-1,c-h-1,-1):
        add(p,list(reversed(rail(j,1-p[-1]%2))))
    p.append(p[-1]^1)
    for j in range(c-h,c):
        add(p,rail(j,p[-1]%2))
    assert p[-1]==2*c+1 and len(p)==4*h+2
    return p


def left_paths(i,j,h):
    if i<j:
        start,target=i,j
        p=[("L",i),*cap(i,h)]
    else:
        start,target=j,i
        p=[("R",j),("L",j),*cap(j,h)]
    add(p,rail(start,1))
    n=target-start-1
    res=[]
    for longer in (False,True):
        t=p[:]
        for c in range(start+1,target):
            add(t,rail(c,int(not (longer and c==target-1))))
        if i<j:
            if n==0 and longer:
                add(t,rail(j,1))
                t.extend([2*j+3,("R",j)])
            else:
                if t[-1]!=2*j:
                    t.append(2*j)
                t.extend([("L",j),("R",j)])
        elif n==0 and longer:
            continue
        else:
            if t[-1]!=2*i:
                t.append(2*i)
            t.append(("L",i))
            t.reverse()
        res.append(t)
    return res


def reflect(v,m):
    if isinstance(v,int):
        return 2*m+1-v
    tag,idx=v
    return ("R" if tag=="L" else "L",m-1-idx)


def ladder_paths(m,i,j,h):
    if h<=min(i,j):
        return left_paths(i,j,h)
    return [[reflect(v,m) for v in reversed(p)]
            for p in left_paths(m-1-j,m-1-i,h)]


def diagonal(m,i,z):
    if not z:
        return [("L",i),("R",i)]
    a=max(0,i-z+1)
    p=[2*a]
    for j in range(a,a+z):
        add(p,rail(j,p[-1]%2))
    p.append(p[-1]^1)
    for j in range(a+z-1,a-1,-1):
        add(p,list(reversed(rail(j,1-p[-1]%2))))
    assert p[-1]==2*a+1
    p.append(2*a)
    # Arc complementary to the distinguished matching edge.
    q=p[:-1]
    idx=q.index(("L",i))
    if q[(idx+1)%len(q)]==("R",i):
        q.reverse()
        idx=q.index(("L",i))
    q=q[idx:]+q[:idx]
    assert q[-1]==("R",i)
    return q


def edges(m):
    e={frozenset((v,v+1)) for v in range(2*m+1)}
    for i in range(m):
        e.update(frozenset(z) for z in pairwise(rail(i,0)))
    return e


def audit_path(p,e,i,j,n):
    assert p[0]==("L",i) and p[-1]==("R",j)
    assert len(p)==n+1 and len(p)==len(set(p))
    assert all(frozenset(z) in e for z in pairwise(p))


def cert(m,i,j,r):
    A=2*r+2*abs(j-i)+2
    h=max(min(i,j),m-1-max(i,j))
    if i==j:
        base=2*r
        P=1<<(base-1).bit_length()
        return diagonal(m,i,(P-base)//4)
    if j==i-1:
        if r%2:
            assert ((r+1)&r)==0
            return [("L",i),2*i,2*i+1,("R",j)]
        base=2*r+4
        P=1<<(base-1).bit_length()
        return ladder_paths(m,i,j,(P-base)//4)[0]
    P=1<<(A-1).bit_length()
    q,offset=divmod(P-A,4)
    assert q<=h and offset in (0,2)
    return ladder_paths(m,i,j,q)[offset//2]


def short_depth_two():
    checked=0
    for m in range(4,9):
        e=edges(m)
        adj={}
        for u,v in e:
            adj.setdefault(u,set()).add(v)
            adj.setdefault(v,set()).add(u)
        for i in range(m):
            for j in range(m):
                if abs(2*(j-i)-3)>7:
                    continue
                a,b=("L",i),("R",j)
                def find(v,steps,seen):
                    if v==b:
                        return [v] if steps==0 else None
                    if not steps:
                        return None
                    for u in adj[v]-seen:
                        out=find(u,steps-1,seen|{u})
                        if out is not None:
                            return [v,*out]
                    return None
                for length in (1,5,13):
                    p=find(a,length,{a})
                    if p is not None:
                        audit_path(p,e,i,j,length)
                        break
                else:
                    raise AssertionError((m,i,j))
                checked+=1
    return checked


def main():
    pcount=ccount=0
    for m in range(2,21):
        e=edges(m)
        for i in range(m):
            for z in range(m+1):
                audit_path(diagonal(m,i,z),e,i,i,4*z+1)
                pcount+=1
            for j in range(m):
                if i==j:
                    continue
                for h in range(max(min(i,j),m-1-max(i,j))+1):
                    ps=ladder_paths(m,i,j,h)
                    for k,p in enumerate(ps):
                        n=4*h+(5 if j==i-1 else 2*abs(j-i)+3)+2*k
                        audit_path(p,e,i,j,n)
                        pcount+=1
    for r in range(1,21):
        m=3*r+6
        e=edges(m)
        for i in range(m):
            for j in range(max(0,i-r),min(m,i+r+4)):
                if abs(2*(j-i)-3)>2*r+3 or (r%2 and (i==j or (j==i-1 and (r+1)&r))):
                    continue
                p=cert(m,i,j,r)
                audit_path(p,e,i,j,len(p)-1)
                # Distinct vertices of an actual connecting physical path.
                fresh=[("ext",t) for t in range(2*r-2)]
                cycle=p+list(reversed(fresh))
                assert len(cycle)==len(set(cycle))
                assert len(cycle)>=4 and (len(cycle)&(len(cycle)-1))==0
                ccount+=1
    print(f"Checked {pcount} simple ladder paths and {ccount} explicit dyadic closures.")
    print(f"Checked {short_depth_two()} additional depth-two endpoint fixtures.")


if __name__=="__main__":
    main()
