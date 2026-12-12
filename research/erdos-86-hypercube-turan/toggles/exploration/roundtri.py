from edge import *
import json
SCALE=10**9
C={}
for r in ["P4","P4+2","P5","P6"]:
    test(r,15)
    run(r)
    d=np.load(r+'.npz')
    a=np.zeros((3,3),dtype=int)
    for i,j in rules[r]:a[i,j]=1
    E=np.array([a[L[:,i],L[:,j]] for i,j in pairs]).T
    ok=np.max([E[:,f].sum(1) for f in links],axis=0)<=3
    U=L[ok]
    m,b=d['M'],d['b']
    ans=np.load('t-'+r+'.npz')['x']
    z=np.floor(ans[:60]*SCALE).astype(np.int64)-500
    B=m[len(U):,:60]@z
    print("worst coef",B.max(),"size",np.abs(z).max()/SCALE)
    assert B.max()<=0
    ks=[]
    u=61
    total=E[ok].sum(1)*SCALE + m[:len(U),:60]@z
    S=[]
    for root in range(9):
        ids=sorted({q[y^k]*3+q[x^k] for x,y in pairs for q in U if q[x]*3+q[y]==root for k in (1,2,4) if k!=x^y})
        n=len(ids)
        idx=np.tril_indices(n)
        nt=len(idx[0])
        g=np.zeros((9,9))
        i,j=(np.array(ids)[z] for z in idx)
        w=ans[u:u+nt]/np.where(i==j,1.,np.sqrt(2))
        g[i,j]=g[j,i]=w
        u+=nt
        g_int=np.rint(SCALE*g).astype(np.int64)
        g_int+=np.eye(9,dtype=np.int64)*(max(0,int(-np.linalg.eigvalsh(g_int)[0]))+20)
        assert np.linalg.eigvalsh(g_int)[0]>0
        ks.append(g_int[np.tril_indices(9)].tolist())
        S.append(g_int)
    assert u==len(ans)
    S=np.stack(S)
    for x,y in pairs:
        z1,z2=(U[:,y^k]*3+U[:,x^k] for k in (1,2,4) if k!=x^y)
        total+=2*S[U[:,x]*3+U[:,y],z1,z2]
    print(r,total.max()/(12*SCALE),np.abs(S).max()/SCALE)
    C[r]={"z":z.reshape(6,10).tolist(),"g":ks}
with open('paths.json','w') as f:
    f.write(json.dumps(C,separators=(',',':')).replace('],[','],\n[').replace('},"','},\n"')+'\n')
