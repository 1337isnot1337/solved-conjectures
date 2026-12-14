"""Integer enclosures for the first crossing."""

from itertools import accumulate

S = 5040000
C = 79*S//14
X = 20*S
U = X-3*C
tail = 45
orders = [d for d in range(8, tail) if 420 % d]
period = {d: {p for p in range(d)
              if any(d % h == 0 and 420 % (d//h) and h*((p+2)//h) <= p
                     for h in range(3, p+1))} for d in orders}


def up(n, d):
    return -(-n//d)


def phi(t, y, g=1):
    j = up(t, y)
    return up(2*j*y-t, g*j*(j+1))


def rows(y, budget, length=7):
    if not y:
        yield ()
        return
    for i in range(min(budget//y[0], length)+1):
        for v in rows(y[1:], budget-i*y[0], length-i):
            yield (i,)+v


def dot(u, v):
    return sum(i*j for i, j in zip(u, v))


def check(a, b, B, maxnodes=250):
    assert 0 <= a <= b < B
    n = up(C-a, b)
    y = [C-i*b for i in range(n)]
    span = [t-a for t in y]
    win = [min(t, B) for t in span]
    other = [phi(U, t, 8) for t in y]
    upper = [min(s, max(phi(X, t), z)) for s, t, z in zip(span, y, other)]
    choices = [c for c in rows(y, X+b) if sum(c) >= 4 and c[0] <= 3
               and (sum(c) == 7 or dot(c, y)+(y[-1] if c[-1] else y[-2]) > X+b)]
    # The menu only selects admissible rows. No completeness of the menu is needed.
    used = 0

    def verify(lo, hi):
        nonlocal used
        used += 1
        if used > maxnodes:
            return False
        for _ in range(5):
            lo = list(accumulate(lo[::-1], max))[::-1]
            hi = list(accumulate(hi, min))
            if any(l > h or l == h > 0 for l, h in zip(lo, hi)) or sum(hi) <= S:
                return True
            L, H = lo[:], hi[:]
            h, l = sum(H), sum(L)
            # The bounds for a support are used only in rows where it is active.
            slope, p = [], []
            before = 0
            for i in range(n):
                m = max(l, S-before)
                if m > 0 and m >= upper[i]:
                    return True
                low, total = L[i], H[i]
                slope.append(max(m*S//span[i], low*S//win[i]))
                loss = max(2*a, min(U, y[i]))
                line = {}
                for d in orders:
                    v = max(m*d//span[i], low*d//win[i], int(m >= other[i]))
                    while (m and v < d and v not in period[d]
                           and (2+v)*y[i] <= 2*d*m+loss):
                        v += 1
                    line[d] = v
                p.append(line)
                before += total
                l -= low
                hi[i] = min(hi[i], upper[i]-l)
                lo[i] = max(lo[i], S-h+total)

            for c in choices:
                if dot(c, H) <= B:
                    continue
                J = sum(c)
                bound = B
                if c[0] < 3:
                    for d in orders:
                        if sum(k*g[d] for k, g in zip(c, p))+2 <= d:
                            bound += up((J-2)*B, d)
                            break
                    else:
                        if (dot(c, slope)-S)*tail <= (J-2)*S:
                            bound += up((J-2)*B, tail)
                z = bound-dot(c, L)
                if z <= 0:
                    return True
                for i, k in enumerate(c):
                    if not k:
                        continue
                    rest, w = z, 0
                    for j in range(i, -1, -1):
                        rest += c[j]*L[j]
                        w += c[j]
                        hi[i] = min(hi[i], up(rest, w))
                # Subtract k times the strict lower bound on the total.
                for k in (1, 2):
                    z = bound-k*S-sum((v-k)*(l if v >= k else h)
                                      for v, l, h in zip(c, L, H))
                    if z <= 0:
                        return True
                    for i, v in enumerate(c):
                        if v > k:
                            hi[i] = min(hi[i], L[i]+up(z, v-k))
                        if v < k:
                            lo[i] = max(lo[i], H[i]-up(z, k-v))
            if lo == L and hi == H:
                break
        if any(l > h or l == h > 0 for l, h in zip(lo, hi)):
            return True
        i = max(range(n), key=lambda j: hi[j]-lo[j])
        if hi[i]-lo[i] <= 1:
            return False
        mid = (hi[i]+lo[i])//2
        return (verify(lo[:i]+[mid]+lo[i+1:], hi[:])
                and verify(lo[:], hi[:i]+[mid]+hi[i+1:]))

    assert verify([0]*n, [min(w, up(B, 3)) for w in win]), (a, b, B)
    return used


def cover(ends, fixed):
    boxes = sum(check(b if fixed else 0, b, B) for b, B in zip(ends, ends[1:]))
    print(f"Intervals {len(ends)-1}  boxes {boxes}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    cover([S,
           5118750, 5197500, 5355000, 5512500, 5591250, 5670000, 5748750,
           5788125, 5827500, 5906250, 5985000, 6142500, 6300000, 6378750,
           6457500, 6536250, 6615000, 6772500, 6851250, 6930000, 7087500,
           7245000, 7323750, 7402500, 7441875, 7481250, 7520625, 7540312,
           7550156, 7555078,
           3*S//2], False)
    cover([3*S//4,
           3858750, 3937500, 4016250, 4055625, 4095000, 4173750, 4252500,
           4331250, 4410000, 4488750, 4567500, 4646250, 4725000, 4882500,
           S], True)
    cover([3*S//2, 7920000, 23*S//14], True)
    cover([23*S//14, 8520000, 8760000, 9000000, 9240000, C//3], True)
