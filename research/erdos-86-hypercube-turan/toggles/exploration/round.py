from flags import *
import json
C,e,M=pickle.load(open('mat.p','rb'))
x=np.load('primal.npz')['x']
a=np.load('out.npz')
z=a['dual']
u=len(e)+1
cert={'mass':[int(round(y*10**13)) for y in x],'dual':{}}
err=e.astype(float)
for (name,(mat,keys)),s in zip(M.items(),[768,768,96,96,48]):
    n=len(keys)
    bases=[np.eye(n)] if name=='-' else pickle.load(open(name+'.base','rb'))
    q=np.zeros((n,n))
    for b in bases:
        k=b.shape[1]
        d=k*(k+1)//2
        blk=z[u:u+d]
        r,c=np.tril_indices(k)
        B=np.zeros((k,k))
        B[r,c]=B[c,r]=blk/np.where(r==c,1,np.sqrt(2))
        q+=b@B@b.T
        u+=d
    G=q*(768//s)
    val=np.linalg.eigvalsh(G)[0]
    shift=max(0,-val)+1e-9
    H=np.rint((G+np.eye(n)*shift)*1e12).astype(np.int64)
    cert['dual'][name]={str(int(k)):[int(x) for x in row[:j+1]] for j,(k,row) in enumerate(zip(keys,H))}
    print(name,n,'range',round(G.min(),3),round(G.max(),3),'primal eig',np.min(np.linalg.eigvalsh(mat@x)),'dual',val, 'round',np.linalg.eigvalsh(H)[0])
    err+=np.einsum("ij,ijk->k",H.astype(float)/1e12*(s/768),mat)
assert u==len(z)
print('weights',min(cert['mass']),sum(cert['mass']))
print("bounds",x@e/32,err.max()/32,"critical",err.argmax())
with open('certificate.json','w') as f:
    json.dump(cert,f,indent=None,separators=(',',':'))
    f.write('\n')
