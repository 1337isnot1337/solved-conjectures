from explore import np,nx,scorefun
def evalg(g,k,Y=None):
    ed=np.array(g.edges());u,v=ed.T
    n=len(g)
    if Y is None:Y=np.ones((1,len(ed)))
    y=Y;m=len(y)
    T=np.zeros((m,n,n));T[:,u,v]=T[:,v,u]=y
    degree=T.sum(axis=2)
    P=T/degree[:,:,None]
    K=np.linalg.matrix_power(P,k)/degree[:,None,:]*np.sum(degree,axis=1)[:,None,None]
    # For each e and y take best of endpoints
    L=np.maximum(K[:,u,:],K[:,v,:])
    return np.min(np.maximum(L[:,:,u],L[:,:,v]),axis=(1,2))
rng=np.random.default_rng(2584)
B=[g for g in nx.graph_atlas_g() if len(g)>1 and nx.is_connected(g) and not nx.is_bipartite(g)]
print(len(B),'candidates',flush=True)
for k in range(3,7):
 best=[]
 for g in B:
    e=len(g.edges())
    Y=np.exp(rng.standard_normal((89,e))*rng.uniform(0,1.5,(89,1)))
    Y[0]=1
    score=evalg(g,k,Y)
    b=score.argmax();best.append((score[b],score[0],nx.to_graph6_bytes(g,header=False)[:-1],Y[b].round(3)))
 print(k,sorted(best,reverse=True)[:3],sorted(best,key=lambda x:x[1],reverse=True)[:2],flush=True)
