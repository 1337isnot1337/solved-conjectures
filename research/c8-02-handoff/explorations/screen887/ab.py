from sixscore import *
def col(G,A,B,ret=False):
    H=((1<<len(G))-1) ^ (A | B)
    for i,a in enumerate(G):
        b,c=(a&A).bit_count(),(a&B).bit_count()
        if (H>>i)&1:
            if b%2==0 and c%2==0:return False
        elif a&H==0:return False
    return True
def find(g):
    G=prep(g);V=(1<<len(G))-1
    result={}
    for A in independent(G,V):
        H=V^A
        if any(a&H==0 for a in G):continue
        m=all(any((G[j]&A).bit_count()==3 for j in bits(G[i])) for i in bits(H&~spread(G,A)))
        W=sum(1<<i for i in bits(H) if (G[i]&A).bit_count()==2)
        z=H&~spread(G,A)
        leaf=sum(1<<i for i in bits(H) if (G[i]&A).bit_count()==3 and G[i]&z)
        if "all" in result and (not m or "max" in result):
            Q=leaf|W
        else:Q=H
        for B in independent(G,Q):
            if col(G,A,B):
                result['all']=(A,B)
                if m:result['max']=(A,B)
                if m and B&~(W|leaf)==0:
                    result['path']=(A,B)
                    return result
    return result
if __name__=='__main__':
    for n,t in arrs(): print(n,find(t),flush=True)
    r=random.Random(887)
    for n in range(8,int(sys.argv[1])):
        vals=Counter()
        ex={}
        for _ in range(25):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            z=find(arr(d))
            vals.update(z.keys())
            vals['total']+=1
            if 'path' not in z:ex['path']=nx.to_graph6_bytes(d,header=False).decode().strip()
        print(n,vals,ex,flush=True)
