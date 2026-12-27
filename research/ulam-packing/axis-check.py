"""Exact coefficient check for the rotation-averaged inequalities, standard library."""
from fractions import Fraction as Rat
from itertools import combinations
from math import comb, factorial, lcm
from pathlib import Path

one = {(0, 0, 0): 1}
inds = tuple(range(6))
rows = [(a, b, c) for c in (1, -1) for a, b in ((1, 0), (0, 1), (-1, -1))]
K6 = ((2, -1, 0), (-1, 2, 0), (0, 0, 4))
Q2 = {(2, 0, 0): 8, (0, 2, 0): 8, (1, 1, 0): 8, (0, 0, 2): 3}


def plus(p, q, k=1):
    u = p.copy()
    for a, x in q.items():
        u[a] = u.get(a, 0) + k*x
    return u


def mul(*polys):
    u = one
    for p in polys:
        result = {}
        for (a,b,c), x in u.items():
            for (d,e,f), y in p.items():
                k = (a+d,b+e,c+f)
                result[k] = result.get(k,0) + x*y
        u = result
    return u


def square(a,b,c):
    u = {(1,0,0): a, (0,1,0): b, (0,0,1): c}
    return mul(u,u)


def lap(p, K):
    res = {}
    for a, x in p.items():
        for i in range(3):
            if not a[i]:
                continue
            for j in range(3):
                y = K[i][j] * a[i] * (a[j] - (i == j))
                if not y:
                    continue
                b = list(a)
                b[i] -= 1
                b[j] -= 1
                z = tuple(b)
                res[z] = res.get(z,0) + x*y
    return res


def denominators():
    ll = [plus(Q2, square(*row), -2) for row in rows]
    h = [{} for _ in inds]
    g = [{} for _ in inds]
    dh, dg = {}, {}
    for i,j in combinations(inds, 2):
        (a,b,c),(d,e,f) = rows[i], rows[j]
        x,y,z = b*f-c*e, c*d-a*f, a*e-b*d
        v = mul(square(8*x+4*y, 4*x+8*y, 3*z), *(ll[t] for t in inds if t not in (i,j)))
        dg = plus(dg,v)
        for t in (i,j):
            g[t] = plus(g[t],v)
        for k in range(j+1,6):
            r,s,t = rows[k]
            v = mul(*(ll[m] for m in inds if m not in (i,j,k)))
            v = plus({},v,(x*r+y*s+z*t)**2)
            dh = plus(dh,v)
            for m in (i,j,k):
                h[m] = plus(h[m],v)
    return h,g,dh,dg


def build(lines):
    h,g,dh,dg = denominators()
    half = {"F":8,"G":5,"B":0,"H":3,"L":5,"M":0}
    scale = {"F":8*1152,"G":1152,"B":1,"H":8,"L":1152,"M":1}
    D = max(half[line[0]]+abs(line[-2]) for line in lines)
    factors, den = [], 1
    for mode,k,a,b,c,p,w in lines:
        assert k in (1,3,4) and w>0 and abs(p)<=20
        m = a*a+b*b-a*b+2*c*c
        assert (m==0) == (p==0)
        power = abs(p)
        v = plus({},square(a,b,c),6)
        if p<0:
            v = plus(plus({},Q2,m),v,-1)
        rem = D-half[mode]-power
        u = mul(*([v]*power+[Q2]*rem))
        denom = scale[mode]*(2*m)**power*2**rem
        den = lcm(den,denom)
        factors.append((mode,k,u,w,denom))
    group = {}
    for mode,k,u,w,denom in factors:
        key = mode,k
        group[key] = plus(group.get(key,{}), u, w*(den//denom))
    mass = {}
    rhs = [[{} for _ in inds] for _ in range(2)]
    for (mode,k), u in group.items():
        wt = mul(u, (dh if mode in "FH" else one), (dg if mode in "FGL" else one))
        mass = plus(mass,wt)
        for j in inds:
            hh = mul(u,h[j],dg if mode=="F" else one) if mode in "FH" else None
            gg = mul(u,g[j],dh if mode=="F" else one) if mode in "FGL" else None
            if mode in "GB":
                co = wt if j in (0,k) else {}
                re = wt if j in (0,k) else gg
            elif mode in "LM":
                co = re = wt if j==0 else gg
            else:
                co = wt if j==0 else hh
                re = co if j in (0,k) else gg
            for b,v in enumerate((co,re)):
                rhs[b][j] = plus(rhs[b][j],wt,5)
                rhs[b][j] = plus(rhs[b][j],v,10) if v is not None else plus(rhs[b][j],wt,2)
    return D,mass,rhs


def verify(D,mass,rhs):
    tmp = mass
    for _ in range(D):
        tmp = lap(tmp,K6)
    lhs = Rat(tmp[0,0,0],6**D*factorial(2*D+1))
    assert lhs>0
    for b in range(2):
        controls = [Rat(0)]*(D+1)
        for j in inds:
            tau = [sum(x*y for x,y in zip(row,rows[j])) for row in K6]
            m = [[6*K6[k][l]-tau[k]*tau[l] for l in range(3)] for k in range(3)]
            v = rhs[b][j]
            for k in range(D+1):
                total = sum(x*tau[0]**a*tau[1]**d*tau[2]**e for (a,d,e),x in v.items())
                controls[D-k] += Rat(total,6**(2*D)*4**k*factorial(k)**2*comb(D,k)*60)/lhs
                v = lap(v,m)
        blocks = [controls]
        for _ in range(3):
            new = []
            for seq in blocks:
                left,right = [],[]
                while seq:
                    left.append(seq[0])
                    right.append(seq[-1])
                    seq = [(a+c)/2 for a,c in zip(seq,seq[1:])]
                new.extend((left,right[::-1]))
            blocks = new
        least = min(min(seq) for seq in blocks)
        print("degree", D, "case", b, "lower bound", round(float(least),12), "exact", least, flush=True)
        assert least>1


if __name__=="__main__":
    filename = Path(__file__).resolve().parent / "axis-weights.txt"
    lines = [(w[0], *map(int,w[1:])) for w in (line.split() for line in filename.read_text().splitlines())]
    verify(*build(lines))
