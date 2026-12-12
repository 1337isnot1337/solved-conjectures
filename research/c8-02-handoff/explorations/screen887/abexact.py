from ab import *
def rowsab(G,A,B):
    H=((1<<len(G))-1) ^ (A|B)
    rows={(1<<i)|(1<<j) for i in bits(H) for j in bits(G[i]&H)}
    for a in G:
        p=(a&A).bit_count();q=(a&B).bit_count()
        if p%2==0 and q%2==0:rows.add(a&H)
    return H,rows
def works(G,A,B,k):
    H,R=rowsab(G,A,B)
    if 0 in R:return None
    z=H
    t=0
    while H:
        for i in bits(H):
            if sum(1 for a in R if a&H==a and (a>>i)&1)<k:
                H ^= 1<<i
                break
        else:return False
    return True
def solves(g,k,maximal=None,path=False):
    G=prep(g);V=(1<<len(G))-1
    for A in independent(G,V):
        H=V^A
        if any(a&H==0 for a in G):continue
        z=H&~spread(G,A)
        if maximal and not all(any((G[j]&A).bit_count()==3 for j in bits(G[i])) for i in bits(z)):continue
        Q=H
        if path:
            Q=sum(1<<i for i in bits(H) if (G[i]&A).bit_count()==2 or (G[i]&A).bit_count()==3 and G[i]&z)
        for B in independent(G,Q):
            if col(G,A,B) and works(G,A,B,k):return A,B
if __name__=='__main__':
    for n,t in arrs(): print(n,solves(t,4,True,True),solves(t,4),solves(t,3),flush=True)
    r=random.Random(887)
    for n in range(8,int(sys.argv[1])):
        vals=Counter();ex={}
        for _ in range(25):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            q=arr(d)
            for l,k,m,p in [('path',4,True,True),('all',4,False,False),('best',3,False,False)]:
                if solves(q,k,m,p): vals[l]+=1
                else:ex[l]=nx.to_graph6_bytes(d,header=False).decode().strip()
            vals['total']+=1
        print(n,vals,ex,flush=True)
