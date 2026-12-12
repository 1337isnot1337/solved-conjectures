import os
for var in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','NUMEXPR_NUM_THREADS','OMP_NUM_THREADS'):os.environ[var]='1'
import numpy as np,networkx as nx
from scipy.optimize import differential_evolution, minimize
def scorefun(g,k):
    ed=np.array(g.edges());u,v=ed.T
    n=len(g);pairs=np.array(np.triu_indices(len(ed))).T; A=ed[pairs[:,0]];B=ed[pairs[:,1]]
    mask=n*A[:,:,None]+B[:,None,:]
    mask=mask.reshape(-1,4)
    def func(Y,output=False):
        y=np.atleast_2d(Y.T);m=len(y);y=np.exp(np.column_stack((np.zeros(m),y)))
        T=np.zeros((m,n,n));T[:,u,v]=T[:,v,u]=y;degree=T.sum(axis=2)
        P=T/degree[:,:,None];K=np.linalg.matrix_power(P,k)/degree[:,None,:]*np.sum(degree,axis=1)[:,None,None]
        if output:return K[0],T[0]
        x=-np.min(np.max(K.reshape(m,n*n)[:,mask],2),1)
        return x if np.ndim(Y)>1 else x[0]
    return func
def trial(g,k,it=300):
    func=scorefun(g,k)
    p=differential_evolution(func,[(-5,5)]*(len(g.edges())-1),vectorized=True,polish=False,popsize=8,maxiter=it,updating='deferred',tol=1e-7,seed=3049)
    q=minimize(func,p.x,method='Nelder-Mead',options={'maxiter':800})
    print(len(g),len(g.edges()),nx.to_graph6_bytes(g,header=False)[:-1],k,round(-q.fun,9),np.exp(q.x).round(4) if q.fun<-2.000001 else '',flush=True)
    if q.fun<-2.00001:
        for x in func(q.x,True):print(x.round(3))
if __name__=='__main__':
    for k in [3,4,5,6]:
        for n in range(3,2*k+5,2):trial(nx.cycle_graph(n),k,120)
