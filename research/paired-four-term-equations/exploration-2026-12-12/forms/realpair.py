import numpy as np
from math import gcd
def run(a,b,target=5000,steps=120):
    N=(target//b+1)*b
    m=N*a//b
    r=b/a
    ones=np.ones(N)
    grid=np.arange(N+1)
    fine=np.arange(m+1)
    def T(x):
        ps=np.r_[0,np.cumsum(x)]
        t=np.diff(np.interp(grid/r,grid,ps))*r
        t[:m]+=np.diff(np.interp(fine*r, grid,ps))
        y=2*(t+t[::-1])
        y[m:]+=r*r*x[:-m]
        y[:-m]+=r*r*x[m:]
        return y
    x=ones
    z=2*r*r+2/r
    for _ in range(steps):
        y=T(x)
        x=y/y.mean()
    y=T(x)
    print(a,b,round(r,7),N,'energy',round(z-np.dot(x,y)/np.dot(x,x),8),round(z-max(y/x),8),round(z-min(y/x),8),'extrema',round(x.min(),4),round(x.max(),4),flush=True)
if __name__=='__main__':
 for a,b in [(1,4),(2,7),(10,39),(40,157),(100,393),(50,197),(20,79),(25,99),(100,397),(50,199),(100,399),(100,401),(20,81),(10,41),(2,9),(1,5)]:
    run(a,b)
