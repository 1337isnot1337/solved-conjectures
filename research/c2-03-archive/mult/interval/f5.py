def antichain(m):
    names = []
    count = [0]*(m+2)
    def rec(cols,n):
        count[n]+=1
        if n==m:print(", ".join(str([c+1 for c,z in enumerate(cols) if i&(1<<c)]) for i,j in cols.items() for _ in range(j)))
        if n>m:
            raise ValueError(names)
        # column code by the incidence of each of the n sets
        # cols[code] is count. choose multiplicities for next step
        L=[(i,x) for i,x in cols.items() if x]
        def add(pos,a,intersection,rest):
            if pos==len(L):
                if not a or a>rest or a<0:return
                if names and a>names[-1][0]:return
                # compute all intersections with new last set
                v=[0]*(1<<n)
                for i,x in intersection.items():v[i]=x
                for b in range(n):
                    for j in range(1<<n):
                        if not j&(1<<b):v[j]+=v[j+(1<<b)]
                if any(k.bit_count()==d for k,d in enumerate(v)):return
                e={i:cols[i]-x for i,x in intersection.items()}
                e.update({i+(1<<n):x for i,x in intersection.items()})
                names.append((a,e))
                rec(e,n+1)
                names.pop()
                return
            i,x=L[pos]
            for y in range(x+1):
                intersection[i]=y
                add(pos+1,a+y,intersection,rest)
        add(0,0,{},m)
    rec({0:m},0)
    print(m,count,flush=True)
for i in [5]:
    antichain(i)
