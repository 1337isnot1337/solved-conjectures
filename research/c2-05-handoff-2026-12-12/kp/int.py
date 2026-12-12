import json, numpy as np,itertools,sys,time
from scipy.optimize import milp,Bounds,LinearConstraint
from pathlib import Path
def solve(d,swap,mode,deadline=4):
    F=[(s^swap,t) for s,t,z in d];n=1+max(int(i) for s,t in F for i in t)
    L=len(d)
    var={(i,v):j+n for j,(i,v) in enumerate((i,v) for i,(s,t) in enumerate(F) for v in t)}
    N=len(var)+n+1
    A=[];b=[]
    def add(vec,B):
        a=np.zeros(N)
        for u,z in vec:a[u]+=z
        A.append(a);b.append(B)
    for i,(s,t) in enumerate(F):
        for v in t:add([(var[i,v],1),(int(v),-1)],0)
        add([(int(x),1) for x in t]+[(var[i,x],-2) for x in t],-2+s)
        add([(int(x),1) for x in t]+[(N-1,-1)],-1-s)
        for j,(u,h) in enumerate(F[:i]):
            if s!=u and len(set(t)&set(h))==1:
                v=next(iter(set(t)&set(h)));add([(var[i,v],1),(var[j,v],1),(int(v),-1)],0)
    c=np.zeros(N);c[:n]=1;c[-1]=.05 if mode==0 else 30.
    z=milp(c,integrality=np.ones(N),bounds=Bounds([1]*n+[0]*(N-n),[200]*n+[300]*len(var)+[1500]),constraints=LinearConstraint(A,-np.inf,b),options={'time_limit':deadline,'threads':1})
    if z.x is None:return None
    y=[int(round(v)) for v in z.x];assert np.max(np.array(A)@y-b)<.01
    return (2*sum(y[:n])-n+4,y[-1],y[:n],[(s,t,{v:y[var[i,v]] for v in t}) for i,(s,t) in enumerate(F)])
if __name__=='__main__':
 for file in ['best-5-48.000','best-5-36.000','best-5-51.000','best-5-54.000','w5']:
    d=json.load(open(file))
    for swap in [0,1]:
        for mode in [0,1]:
            z=solve(d,swap,mode)
            if z:
                print(file,swap,mode,*z[:3],flush=True)
                Path(f'int-{file}-{swap}-{mode}').write_text(json.dumps(z))
