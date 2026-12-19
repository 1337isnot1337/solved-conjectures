"""Integer certificate for the absolute packet inequality. Run with assertions enabled."""
from functools import cache

UNIT = 1 << 64
H = 128
N = 2048


def ceil(a, b):
    return -((-a) // b)


@cache
def unit_log(a, b):
    """Lower bound for UNIT*log(a/b) when 1 <= a/b <= 2. Error < 26."""
    assert b <= a <= 2*b
    p, q = a-b, a+b
    return sum((2*UNIT*p**j)//(j*q**j) for j in range(1, 50, 2))


def log_lo(a, b):
    if a < b:
        return -log_hi(b, a)
    k = a.bit_length() - b.bit_length()
    if a < b << k:
        k -= 1
    return k*unit_log(2, 1) + unit_log(a, b << k)


def log_hi(a, b):
    if a < b:
        return -log_lo(b, a)
    k = a.bit_length() - b.bit_length()
    return log_lo(a, b) + 26*(k+1)


def integrand_hi(i):
    if not i:
        return 0
    d = i*(H+i)*(1 << 30)
    y = ceil(UNIT*d, d+H*H)
    for _ in range(30):
        y = ceil(y*y, UNIT)
    return ceil(y*i*i, (H+i)**2)


def lower_lines():
    """Lower hull of nodal values of g(r) - m log r, scaled by UNIT."""
    lines = []
    area, last = 0, 0
    for i in range(1, 64*H+1):
        new = integrand_hi(i)
        area += last+new
        last = new
        if 4*i < H:
            continue
        d = i*UNIT//H - log_hi(i+H, H)
        a = 2*i*i*d//(i*i+H*i+H*H) - ceil(area,H) - ceil(UNIT,2*H*H)
        b = log_hi(i*i, H*(H+i))
        while len(lines) > 1:
            u, v = lines[-2]
            w, z = lines[-1]
            assert v < z < b
            if (w-u)*(b-z) < (a-w)*(z-v):
                break
            lines.pop()
        lines.append((a,b))
    # Concavity of the lower envelope allows linear interpolation in m.
    out = []
    pos = 0
    for i in range(N+1):
        def value(j):
            a, b = lines[j]
            return N*a-i*b
        while pos+1 < len(lines) and value(pos+1) <= value(pos):
            pos += 1
        out.append(value(pos)//N - ceil(42*UNIT,8*H*H))
    return out


def upper_lp(i):
    """Outward bounds for UNIT*f(i/N), f(t)=t log t."""
    if i == 0:
        return 0, 0
    return i*log_lo(i,N)//N, ceil(i*log_hi(i,N),N)


def penalty(i, lo, hi):
    # All grid arguments are in units of 1/N. Return a lower bound
    # on 6*UNIT times the sum of the two entropy losses.
    base = max(0, i-2*hi)
    extra = min(N//4, N-i) - base
    assert extra >= 0
    left = right = 0
    for j in (1, 2, 3, 4, 6, 8):
        c, e = 100**j - 61**j, 100**j
        x, y = c*max(0, i-hi), e*N
        h = x*(2*y+x)*UNIT//(2*y*y)
        left = max(left, max(0, 2*i-3*hi)*h - 3*j*hi*(UNIT//2))
        if lo:
            x, y = c*lo, 3*e*(N-i+lo)
            h = x*(2*y+x)*UNIT//(2*y*y)
            right = max(right, (3*base+extra)*h-j*extra*(UNIT//2))
    return (left+right)//N


def verify():
    g = lower_lines()
    low, high = zip(*(upper_lp(i) for i in range(N+1)))
    leaves = 0
    for i in range(N):
        def chord(a):
            return ceil(UNIT,8*N*a) if a else ceil(3*UNIT,8*N)
        error = 5*chord(i)+4*chord(N-1-i)
        def residual(m,l):
            # The entropy upper bound 6*b(m,l) minus 6 times
            # the lower envelope at m, with outward rounding.
            return (-5*low[m]-4*low[N-m]+2*high[m-l]+2*high[l]
                    +high[N-m+l]+high[N-l]-6*g[m])
        stack = [(max(0,(i-N//4)//2,i-N//2), (i+2)//2)]
        while stack:
            lo, hi = stack.pop()
            if 2*lo > i+1 or lo >= hi:
                continue
            assert lo <= i
            value = max(residual(i,lo),residual(i+1,lo))+error
            if value < 0 or value < penalty(i,lo,hi):
                leaves += 1
                continue
            assert hi-lo > 1, (i,lo,hi,value-penalty(i,lo,hi))
            mid = (lo+hi)//2
            stack.extend(((lo,mid),(mid,hi)))
    print("Passed",64*H-H//4,"source intervals and",leaves,"entropy rectangles")


if __name__ == "__main__":
    verify()
