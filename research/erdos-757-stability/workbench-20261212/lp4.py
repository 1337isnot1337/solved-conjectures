import itertools as it
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import linprog
from collections import Counter
from functools import lru_cache
# type d,c,h, s= number of adjacent hard cheap on D-edges
def Ctypes():
    for d in (2,3):
      for c in range(d):
        for h in range(d-c):
            for s in range(h+1):
                yield (d,c,h,s)
Cs=list(Ctypes())
def hard(t):
    return t[0]==2 or t[1]!=0

def code(t):
    if isinstance(t,int):return 'dcuv'[t]
    d,c,h,s=t
    return f'{d}{c}{h}{s}'

def cols(params,reg=False):
  # obj maximize U*#hardcheap or degree2, V*#T low, W*e3 after min t1.
  U,V,W=params
  for t in Cs:
    d,c,h,s=t
    if reg and d!=3:continue
    # h cheap adj, b-h expensive
    b=d-1-c
    a=Counter(dict(N=1,T=1,Y=3-d,C=c,B=b,CE=b-h,Hcross=(s if not hard(t) else s-h)))
    a['S',t]=-2
    a['col',t]=h
    a['hard',t]=s
    a['easy',t]=h-s
    yield ('T',code(t)),a
  for d,c,i in [(2,0,0),(3,1,1),(3,0,2),(3,0,3)]:
    if reg and d!=3:continue
    b=d-c-(2 if i<3 else 3)
    a=Counter(dict(N=1,T=1,Y=3-d,C=c,B=b,CE=-b))
    a['S',i]=-4 if i!=3 else -6
    yield ('T',code(i)),a
  for D in ((3,) if reg else (2,3)):
    for b in range(D+1):
      for l in range(D-b+1):
        for chosen in it.combinations_with_replacement(Cs,l):
            if any((reg and d!=3) or l-1>h or sum(map(hard,chosen))-hard(t)>s or l-1-sum(map(hard,chosen))+hard(t)>h-s for t in chosen for d,c,h,s in [t]):continue
            for other in it.combinations_with_replacement(range(4),D-b-l):
                if reg and 0 in other:continue
                if not OK(params,D,b,chosen,other):continue
                a=Counter(dict(N=1,Y=3-D,B=-2*b))
                for v in chosen+other:
                    a['S',v]+=1
                for t in chosen:
                    a['col',t]-=l-1
                    a['hard',t]-=sum(map(hard,chosen))-hard(t)
                    a['easy',t]-=l-1-sum(map(hard,chosen))+hard(t)
                if l>1:
                    # 1 witness slot per lost X, unless witness occupied.
                    a['wit']-=l-1
                    if all(t[2]==2 for t in chosen):
                        a['hi']-=l-1
                if b and (not l or all(t[2]>=1 for t in chosen)):
                    a['wit']+=min(b,3)
                    if b==1:a['hi']+=1
                yield ('X',D,b,tuple(map(code,chosen+other))),a

def OK(params,D,b,chosen,other):
    U,V,W=params; l=len(chosen); y=sum(i!=3 for i in other)
    for t in chosen:
        d,c,h,s=t
        lost=h-l+1
        if y<lost:return False
        if y==lost:
            # hard cover count definition uses d2 or incident triple. A disappearing
            # triple can decrease other cheap stresses, an appearing one can increase.
            delta = int(D==2 or b>0)-hard(t)+sum(i in (0,1) for i in other)
            delta -= s-sum(map(hard,chosen))+hard(t)
            penalty=U*delta + V*(d-D) + W*(b-c)
            if U>0:penalty-=2*c*U
            if U<0:penalty+=2*b*U
            if penalty>0:return False
    return True
def solve(params=(0,1,-10),reg=False,show=True):
    cols0=dict(cols(params,reg));columns=list(cols0.values())
    names=set.union(*(set(a) for a in columns))
    def v(key):
        return np.array([a[key] for a in columns])
    eq=[k for k in names if (isinstance(k,tuple) and k[0]=='S') or k in ('B','Hcross')]
    le=[k for k in names if isinstance(k,tuple) and k[0] in ('col','hard','easy')]
    goal=5*v('N')-11*v('T')-2*v('Y')/3
    res=linprog(goal,A_eq=csc_matrix([v('T')]+[v(k) for k in eq]),b_eq=[1]+[0]*len(eq),
             A_ub=csc_matrix([v('CE'),7*v('Y')-3*v('N'),-v('wit')]+[-v(k) for k in le]),b_ub=[0]*(len(le)+3),method='highs')
    if show:
        print(params,reg,len(columns),round(res.fun,6))
        for val,k in zip(res.x,cols0):
            if val>1e-5:print('%6.3f'%val,k)
    return res.fun
if __name__=='__main__':
    for reg in [True,False]:
        for p in [(0,-1,10),(0,-10,1),(1,-100,10),(1,-1,-2),(1,0,0),(100,1,-10)]:
            solve(p,reg)
