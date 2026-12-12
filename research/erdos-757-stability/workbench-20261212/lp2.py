from lp1 import *
def make(weights=(0,0,0),regular=False):
    a,g,f=weights
    def valid(d,b,t,u,y,z):
        r,B,c,h=t;D=1+B+c
        if u-1>h or (regular and D<3):return False
        change=y-(h-u+1)
        return a*(change if a>=0 else -(h-u+1))+g*(D-d)+f*(b-c)>=0
    def pick(t):
        r,b,c,h=t
        v=Counter(dict(norm=1,Double=b,Triple=c,Def=3-r-b-c))
        v["D2"]=(b-h if r==1 else -b)
        v["P2"]=4*(r==2)
        v["P3"]=6*(r==3)
        v["I"]=4*r-8+1.5*b+(2/3)*c
        v["S"]=3*r-6+b+(1/3)*c
        v["Y"]=3-b-c-r
        v["T3"]=c*(r==1)
        v["lo"]=r==1 and b+c==1
        return v
    T={};LE=set()
    for t in E:
        if regular and sum(t[:3])<3:continue
        T[t]=pick(t)
    for d in ((3,) if regular else (2,3)):
        for u,y,z in product(range(d+1),repeat=3):
            b=d-u-y-z
            if b<0:continue
            for xc in multisets(C,u):
                if any(not valid(d,b,t,u,y,z) for t in xc):continue
                v=Counter(dict(P2=-y,P3=-z,Double=-2*b,I=3-d,S=3-d,nX=1,Y=3-d))
                for t in xc:
                    for k,V in pick(t).items():v[k]+=V*.5
                    r,B,c,h=t;D=1+B+c
                    v[('coll',t)]+=u-1-h/2;LE.add(('coll',t))
                    if u==3:
                        assert h==2
                    if b>=2 and u:v['Sing']+=1
                    # maximum cheap dual swaps
                    v[('rev',D,c,d,b)]+=1
                    v[('rev',d,b,D,c)]-=1
                    v[('hup',d,b)]+=u-1
                    v[('hup',D,c)]-=h
                    v[('hdown',D,c)]+=h
                    v[('hdown',d,b)]-=u-1+y
                T[d,b,xc,y,z]=v
    return T,LE

def solve(weights=(0,0,0),goal='I',regular=False,show=True):
    T,LE=make(weights,regular)
    def row(k):return np.array([v[k] for v in T.values()])
    A=[row('D2'), 7*row('Y')-9*row('norm')-9*row('nX')/4]
    # Normalize by t. p<=-1 required 6n-7m<=-4, i.e. 7Y<=3n-12.
    A[-1]=7*row('Y')-3*(row('norm')+row('nX'))
    A.extend(row(k) for k in LE)
    eq=[row(k) for k in ['Double','P2','P3','norm']];rhs=[0,0,0,1]
    if not any(weights):
        for k in set().union(*[set(v) for v in T.values()]):
            if isinstance(k,tuple):
                if k[0]=='rev':
                    eq.append(row(k));rhs.append(0)
                elif k[0].startswith('h'):
                    A.append(row(k))
    res=linprog(row(goal),A_ub=A,b_ub=[0]*len(A),A_eq=eq,b_eq=rhs,method='highs')
    if show:
        print(weights,goal,round(res.fun,5))
        for a,b in zip(res.x,T):
            if a>1e-7:print(round(a,4),b)
    return res.fun
if __name__=='__main__':
    for regular in (True,False):
        for w in [(0,0,0),(100,1,-10),(10,1,-100),(10,100,-1),(10,100,1)]:solve(w,regular=regular)
