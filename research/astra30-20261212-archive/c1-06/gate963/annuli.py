import z3 as z,sys,time
def solve(k,n=None,sym=0,timeout=10000):
    if not n:n=(1<<k)+1
    s=z.SolverFor('QF_LRA');s.set('timeout',timeout)
    x=[z.Real('x%d'%i) for i in range(n)]
    s.add(x[0]==0, x[-1]==1)
    for a,b in zip(x,x[1:]):s.add(b>a)
    if sym==1:
        for i in range(n//2+1):s.add(x[i]+x[n-1-i]==1)
    else:s.add(x[1]>=1-x[-2])
    for i in range(n if sym!=1 else n//2+1):
        c=[0]+[z.Real('c%d_%d'%(i,j)) for j in range(1,k+1)]
        s.add(c[-1]>=x[i],c[-1]>=1-x[i])
        for j in range(k):
            s.add(c[j+1]>2*c[j])
            for r in range(n):
                if i==r:continue
                d=x[i]-x[r] if i>r else x[r]-x[i]
                s.add(z.Or(d<=c[j],d+c[j]>=c[j+1]))
    a=time.time();p=s.check(); print(k,n,sym,p,round(time.time()-a,4),flush=True)
    if p==z.sat:print([s.model()[xx]for xx in x],flush=True)
if __name__=='__main__':
 for k in [2,3,4,5]:
    for sym in [1,0]:solve(k,sym=sym,timeout=42000)
