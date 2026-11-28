import numpy as np, sys
alpha=(np.sqrt(5)-1)/2
N=int(sys.argv[1]) if len(sys.argv)>1 else 20000
rs=[1,2,3,5,8,13,21,34,55,100,200,500,1000]
best={r:(-1e9,1e9) for r in rs}   # max of n*M_r - r, min of n*m_r - r
k=np.arange(1,N+1)
pts=(k*alpha)%1.0
for n in list(range(10,2000))+list(range(2000,N+1,7)):
    x=np.sort(pts[:n]); g=np.diff(np.concatenate([x,[x[0]+1]]))   # n gaps, circular
    G=np.concatenate([g,g]); cs=np.concatenate([[0],np.cumsum(G)])
    for r in rs:
        if r>=n: continue
        w=cs[r:r+n]-cs[:n]
        hi=n*w.max()-r; lo=n*w.min()-r
        b=best[r]; best[r]=(max(b[0],hi),min(b[1],lo))
for r in rs: print(f"r={r:5d}  sup_n (n*M_r - r) = {best[r][0]:.4f}   inf_n (n*m_r - r) = {best[r][1]:.4f}")
