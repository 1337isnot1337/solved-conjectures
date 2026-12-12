"""Integer and rational certificates for neighboring binary prefixes."""
from collections import deque
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt


def reflect(p, a):
    d = len(p)-1
    return tuple((-1)**(d+i)*sum(comb(j,i)*a**(j-i)*p[j]
                 for j in range(i,d+1)) for i in range(d+1))


def possibly_small(p):
    """A rejection proves M(p)>47/25 by a root-power polynomial."""
    d = len(p)-1
    for m in (1,2,4,8,16,32,64,128):
        if any(abs(c)*25**m > comb(d,i)*47**m for i,c in enumerate(p)):
            return False
        if sum(c*c for c in p)*25**(2*m) <= 47**(2*m):
            return True
        if m < 128:
            p = tuple(sum((-1)**(d+j)*p[j]*p[2*i-j]
                      for j in range(max(0,2*i-d), min(d,2*i)+1))
                      for i in range(d+1))
    return True


def divides(f, p):
    r = list(p)
    while len(r) >= len(f):
        offset, lead = len(r)-len(f), r[-1]
        for j,c in enumerate(f):
            r[offset+j] -= lead*c
        r.pop()
    return not any(r)


def irreducible(p):
    # A proper factor has degree <= 2. M(f) <= M(p) <= sum |p_i|.
    for c in (-1,1):
        if divides((c,1),p):
            return False
        if len(p) >= 5:
            bound = 2*sum(map(abs,p))
            if any(divides((c,b,1),p) for b in range(-bound,bound+1)):
                return False
    return True


def candidates(a, d):
    caps = [47*comb(d,i)//25 for i in range(d+1)]
    middle = [range(-cap,cap+1) for cap in caps[2:d]]
    boxed, small, kept = 0, 0, set()
    for v in product(*middle):
        for c0, ca in product((-1,1),repeat=2):
            p = [c0,0,*v,1]
            residual = ca-sum(c*a**i for i,c in enumerate(p))
            if residual % a:
                continue
            p[1] = residual//a
            r = reflect(p,a)
            if abs(p[1]) > caps[1] or any(abs(c)>b for c,b in zip(r,caps)):
                continue
            boxed += 1
            if possibly_small(p) and possibly_small(r):
                small += 1
                if irreducible(p):
                    kept.add(tuple(p))
    return boxed, small, kept


def magnitude(z):
    squared = sum(x*x for x in z)
    scale = 10**10
    lower = isqrt(squared.numerator*scale**2//squared.denominator)
    return F(lower,scale), F(lower+1,scale)


def taylor_magnitudes(p, center):
    a,b = center
    bounds = []
    for j in range(len(p)):
        re,im = 0,0
        for k in reversed(range(j,len(p))):
            re,im = re*a-im*b+comb(k,j)*p[k], re*b+im*a
        bounds.append(magnitude((re,im)))
    return bounds


def check_carry_box():
    p, radius = (1,-1,2,-2,1), F(1,1000)
    caps = [0]*4
    for real in (10707,-707):
        center = F(real,10000), F(7587,10000)
        t = taylor_magnitudes(p,center)
        tail = sum(t[k][1]*radius**k for k in range(2,5))
        assert t[0][1]+tail < t[1][0]*radius  # Rouche
        dp = t[1][0]-sum(k*t[k][1]*radius**(k-1) for k in range(2,5))
        lo,hi = magnitude(center)
        gap = max(lo-1,1-hi)-radius
        assert min(dp,gap)>0
        for i in range(4):
            coeff = taylor_magnitudes(p[i+1:],center)
            upper = sum(v[1]*radius**k for k,v in enumerate(coeff))
            caps[i] += 2*upper/(dp*gap)
    assert all(v<c for v,c in zip(caps,(5,7,9,5)))


def forward(v,k):
    a,b,c,d = v
    return k-d, a+d, b-2*d, c+2*d


def backward(v,k):
    a,b,c,e = v
    d = k-a
    return b-d, c+2*d, e-2*d, d


def reachable(step):
    queue = deque([(0,0,0,0)])
    seen = set(queue)
    while queue:
        v = queue.popleft()
        for k in (-1,0,1):
            w = step(v,k)
            if max(map(abs,w))<=10 and w not in seen:
                seen.add(w)
                queue.append(w)
    return seen


def check_quartic():
    check_carry_box()
    start, finish = reachable(forward), reachable(backward)
    core = start & finish
    assert (len(start),len(finish),len(core)) == (8537,1119,69)
    row = dict.fromkeys(core,1)
    for _ in range(40):
        row = {v: sum((1+(k==0))*row.get(forward(v,k),0)
                      for k in (-1,0,1)) for v in core}
    assert max(row.values()) == 2301480418519592
    assert max(row.values()) < F(2425,1000)**40
    assert F(2425,1000)*F(1648722,1000000) < 4


def check_golden():
    term = total = F(1)
    for j in range(1,12):
        term /= 2*j
        total += term
    lo,hi = F(1648720,1000000), F(1648722,1000000)
    assert lo < total < total+term/23 < hi
    fib = [0,1]
    for _ in range(36):
        fib.append(fib[-1]+fib[-2])
    assert all(fib[j+3]-1>hi**j for j in range(1,35))
    # Binet gives F_(j+3)-1 <= phi^(j+3)/sqrt(5).
    phi_hi, sqrt5_lo = F(161804,100000), F(2236,1000)
    assert sqrt5_lo**2 < 5 < (2*phi_hi-1)**2 and phi_hi<lo
    assert phi_hi**38 < sqrt5_lo*lo**35


if __name__ == "__main__":
    expected = {(-1,-1,1),(1,-1,1),(-1,1,-2,1),(1,0,-1,1),
                (-1,1,0,-2,1),(1,-1,2,-2,1)}
    for a in (1,2):
        found = set()
        for d in range(2,6):
            boxed,small,kept = candidates(a,d)
            print(f"a={a} d={d}: {boxed} boxed, {small} after Graeffe, "
                  f"{len(kept)} irreducible")
            found.update(kept)
        assert found == (expected if a==1 else set())
    check_quartic()
    check_golden()
    print("The 69-state carry bound and the golden cutoff both pass.")
