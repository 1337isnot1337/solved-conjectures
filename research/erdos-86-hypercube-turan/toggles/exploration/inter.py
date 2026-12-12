from interior import *
def permuting(keys,rev,perm):
    def apply(x):
        a=np.array([(x//3**(3-j))%3 for j in range(4)])
        return sum(3**(3-j)*rev[a[perm[j]]] for j in range(4))
    return np.array([np.where(keys==apply(k))[0][0] for k in keys])
def split(M):
    result={}
    for name,(mat,keys) in M.items():
        if name=='-':
            result[name]=(mat,keys)
            continue
        ops={'0000':[(1,'0123'),(0,'3210'),(0,'1032')],
             '0001':[(0,'0213')],
             '0011':[(0,'1032'),(2,'2301')],
             '0012':[(1,'1032')]}[name]
        bases=[np.eye(len(keys))]
        for i,order in ops:
            rev=[[0,1,2],[0,2,1],[1,0,2]][i]
            idx=permuting(keys,rev,list(map(int,order)))
            assert np.all(mat==mat[idx][:,idx])
            tmp=[]
            for b in bases:
                vals,vects=np.linalg.eigh(b.T@b[idx])
                for s in [-1,1]:
                    vec=b@vects[:,vals*s>0.9]
                    if vec.shape[1]:tmp.append(vec)
            bases=tmp
        pickle.dump(bases,open(name+".base","wb"))
        for j,q in enumerate(bases):
            m=np.einsum("iv,ijk,jw->vwk",q,mat,q,optimize=True)
            m[np.abs(m)<1e-13]=0.
            result[name+str(j)]=(m,np.arange(len(m)))
    print([len(m) for m,k in result.values()],flush=True)
    return result
if __name__=='__main__':
    C,e,M=pickle.load(open('mat.p','rb'))
    solve(C,e,split(M))
