from verify import *
import numpy as np, cvxpy as cp
def generate(N,D):
    obj,mats=forms(N,D)
    variables=sorted({k for mat in mats.values() for row in mat for f in row for k in f if k!=("one",)})
    d=len(variables)
    v=cp.Variable(d)
    z=cp.hstack((1,v))
    keys=[("one",)]+variables
    def arr(dic): return [float(dic.get(k,0)) for k in keys]
    def scale(key,n):
        if key=="origin":return np.array([1/math.sqrt(fac(2*i)) for i in range(n)])
        return np.ones(n)
    cons={}
    for key,mat in mats.items():
        n=len(mat)
        mult=scale(key,n)
        vec=np.array([[arr(e) for e in row]for row in mat])*mult[:,None,None]*mult[None,:,None]
        con=cp.reshape(vec.reshape((-1,d+1))@z,(n,n),order="C")
        cons[key]=con>>0
    prob=cp.Problem(cp.Maximize(arr(obj)@z),list(cons.values()))
    prob.solve(solver="CLARABEL",tol_gap_abs=1e-8,tol_feas=1e-8,tol_gap_rel=1e-8)
    print(prob.status,prob.value,1-prob.value/(2*D),flush=True)
    print("variables",dict(zip(keys[1:],map(float,v.value))),flush=True)
    for kk,cn in cons.items(): print(kk,round(float(np.linalg.norm(cn.dual_value)),6))
    return
    B=10**16
    proof={"degree":N,"cap":D,"denominator":B,"vectors":{}}
    for key,cons0 in cons.items():
        if cons0.dual_value is None: return
        L,V=np.linalg.eigh(cons0.dual_value)
        ww=np.sqrt(np.maximum(0,L))[:,None]*V.T*scale(key,len(L))[None,:]
        proof["vectors"][key]=[[round(float(i)*B)for i in row] for row in ww]
    with open(f"cap{D}-n{N}.json","w") as f:json.dump(proof,f,separators=(',',':'))
if __name__=="__main__":generate(int(sys.argv[1]),int(sys.argv[2]))
