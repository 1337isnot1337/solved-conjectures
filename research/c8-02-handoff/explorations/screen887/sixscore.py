from peel import *
def forced(G, S, k=5):
    H=((1<<len(G))-1)^S
    rows=inc(G,S)
    if 0 in rows:return -len(G)-1,None
    loc=[[] for a in G]
    for a in rows:
        for i in bits(a):loc[i].append(a)
    d=[len(a) for a in loc]
    q=[i for i in bits(H) if d[i]<k]
    while q:
        i=q.pop()
        for a in loc[i]:
            if a&H==a:
                for j in bits((a & ~(1<<i))):
                    d[j] -= 1
                    if d[j]==k-1:q.append(j)
        H ^= 1<<i
    return -H.bit_count(), (H,d)

def check(g,out=False):
    G=prep(g);V=(1<<len(g))-1
    best={}
    for S in independent(G,V):
        H=V^S
        ys=[(a&S).bit_count() for a in G]
        z=Counter(ys)
        t=S.bit_count()
        w=sum(1<<i for i in bits(H) if ys[i]%2==0)
        ed=sum((G[i]&w).bit_count() for i in bits(w))//2
        odd=z[1]+z[3]
        p,d=forced(G,S)
        for c in (-1,0,1):
            for skip in (0,1):
                if skip and z[4]:continue
                r=(odd,c*t)
                k=(c,skip)
                if k not in best or r>best[k][0]: best[k]=[r,0,p,S,p,S]
                if r==best[k][0]:
                    a=best[k]
                    a[1]+=1
                    if p<a[2]:a[2]=p;a[3]=S
                    if p>a[4]:a[4]=p;a[5]=S
    if out:print(best)
    return {k[0]:[sum(a[2]<0 for kk,a in best.items() if kk==(k[0],1)),sum(a[4]<0 for kk,a in best.items() if kk==(k[0],1))] for k in best}
if __name__=='__main__':
    for n,t in arrs(): print(n,check(t,True))
    r=random.Random(887)
    for n in range(8,int(sys.argv[1])):
        vals=Counter()
        ex={}
        for _ in range(12):
            d=nx.random_regular_graph(4,n,seed=r)
            if not nx.is_connected(d) or any(len(t)>=4 for t in nx.find_cliques(d)):continue
            for c,(x,y) in check(arr(d)).items():
                if x:vals[c,'some']+=1
                if y:vals[c,'all']+=1
                if y and c not in ex:ex[c]=nx.to_graph6_bytes(d,header=False).decode().strip()
        print(n,vals,ex,flush=True)
