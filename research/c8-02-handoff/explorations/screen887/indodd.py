from peel import *
def cr(g):
    G=prep(g);V=(1<<len(g))-1
    best=[len(g)*4,0]
    for S in independent(G,V):
        H=V^S
        if any(not (a&H) for a in G):continue
        w=sum(1<<i for i in bits(H) if not (G[i]&S).bit_count()%2)
        val=sum((G[j]&w).bit_count() for j in bits(w))//2
        best=min(best,[val,S])
        if not val: break
    return best
if __name__=='__main__':
    for name,t in arrs():
        print(name,cr(t),flush=True)
    rr=random.Random(887)
    for n in range(7,int(sys.argv[1])):
        k=Counter();sample={}
        for _ in range(50):
            d=nx.random_regular_graph(4,n,seed=rr)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            v,s=cr(arr(d))
            k[v]+=1
            if v>0:sample[v]=nx.to_graph6_bytes(d,header=False).decode().strip()
        print(n,k,sample,flush=True)
