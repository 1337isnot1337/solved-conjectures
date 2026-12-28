"""Checks on samples for the proof on random monomial algebras. Not part of the proof.
Usage: check.py SECONDS SEED | check.py --control"""
import math, random, sys, time
P = 1000003

def need(ok, what):
    if not ok:
        raise SystemExit("FAILED: " + what)

def monos(n, d):
    if n == 1:
        yield (d,)
        return
    for a in range(d + 1):
        for r in monos(n - 1, d - a):
            yield (a,) + r

def divides(g, u):
    return all(x <= y for x, y in zip(g, u))

def up(u, i):
    return u[:i] + (u[i] + 1,) + u[i + 1:]

def rank(rows):
    piv, r = {}, 0
    for row in rows:
        row = {k: v % P for k, v in row.items() if v % P}
        while row:
            k = min(row)
            if k not in piv:
                inv = pow(row[k], P - 2, P)
                piv[k] = {j: v * inv % P for j, v in row.items()}
                r += 1
                break
            c = row[k]
            for j, v in piv[k].items():
                w = (row.get(j, 0) - c * v) % P
                if w: row[j] = w
                else: row.pop(j, None)
    return r

def lead(u):
    return u.index(max(u))

def first_model(rng, shift):
    """Lemma 6 with ranks, the step (1) and the shape of a loss."""
    n, D = rng.choice([(3, 7), (3, 10), (3, 13), (4, 6), (4, 7)])
    p = rng.choice([D ** -2, D ** -1.5, D ** -2.5, 0.5 / D])
    B = [g for e in range(1, D + 1) for g in monos(n, e) if rng.random() < p]
    B += [tuple(D if i == j else 0 for j in range(n)) for i in range(n)]
    level = [[u for u in monos(n, d) if not any(divides(g, u) for g in B)] for d in range(D + 1)]
    ell = [rng.randrange(1, P) for _ in range(n)]
    applied = 0
    for d in range(D - 1):
        now, nxt = level[d], set(level[d + 1])
        socle = any(all(up(u, i) not in nxt for i in range(n)) for u in now)
        plane = all((a, d + 1 - a) + (0,) * (n - 2) in nxt for a in range(d + 2))
        if plane and (socle or len(now) > len(nxt)):
            rk = rank([{up(u, i): ell[i] for i in range(n) if up(u, i) in nxt} for u in now])
            need(rk + shift < min(len(now), len(nxt)), "Lemma 6: the map has maximal rank")
            applied += 1
        if n == 3:
            img = [up(u, lead(u)) for u in now]
            need(len(set(img)) == len(img), "phi is not injective")
            v = ((d + 1) // 2, (d + 2) // 2, 0)
            need(all(up(u, lead(u)) != v for u in monos(3, d)), "v_d is in the image of phi")
            lost = [u for u, w in zip(now, img) if w not in nxt]
            for u in lost:
                i = lead(u)
                for g in B:
                    if divides(g, up(u, i)):
                        need(g[i] == u[i] + 1 and max(g) == g[i] and 3 * g[i] > d, "shape of a loss")
            if not lost and v in nxt:
                need(len(nxt) >= len(now) + 1, "step (1)")
    return applied

def lemma7(rng):
    """The two counts in Lemma 7, with a smaller constant in T so that wide monomials occur."""
    tau = rng.choice([2, 3])
    d = rng.randrange(32, 72)
    p = 1 / rng.randrange(d * d, 2 * d * d)
    T = lambda k: tau * (k + 1)
    gamma, kinds = set(), {}
    for u in monos(3, d):
        i = lead(u)
        s = d - u[i]
        k = next(k for k in range(99) if s * 2 ** (k + 1) > d) if s else 0
        for j in range(3):
            l = 3 - i - j
            if j == i or u[j] < u[l]: continue
            if s and u[j] * u[l] * p * d >= T(k):
                kinds.setdefault((i, j, k), []).append(u)
            else:
                for x in range(u[j] + 1):
                    for y in range(u[l] + 1):
                        g = [0] * 3
                        g[i], g[j], g[l] = u[i] + 1, x, y
                        gamma.add(tuple(g))
    for (i, j, k), us in kinds.items():
        l = 3 - i - j
        beta = 2 ** k * T(k) / (p * d * d)
        gi = [x for x in range(d + 1) if d / 8 < x <= d / 4]
        gj, gl = int(d / 2 ** (k + 2)), int(beta)
        need(len(gi) * (gj + 1) * (gl + 1) >= T(k) / (64 * p) * (1 - 1e-9), "size of Q")
        need(3 * max(gi[-1], gj, gl) <= d, "largest exponent in Q")
        for u in us:
            need(u[i] >= gi[-1] and u[j] >= gj and u[l] >= gl, "Q does not divide a wide monomial")
    bound = 3 * (1 + 2 * sum(2.0 ** -k * 5 * T(k) / p for k in range(60)))
    need(len(gamma) <= bound, "size of Gamma")
    need(all(3 * max(g) > d for g in gamma), "largest exponent in Gamma")
    return len(kinds)

def configuration(rng):
    """Section 4.2: one monomial in every region, in 3 or 4 variables."""
    n = rng.choice([3, 3, 4])
    D = rng.randrange(260, 420) if n == 3 else rng.randrange(170, 200)
    k, eps, j = 4 * n, 1 / (4 * n * n), D // (2 * n)
    d = D - j
    def draw(ok):
        while True:
            u = ok()
            if u and min(u) >= 0: return u
    def centre():
        u = [rng.randrange(D // n - int(eps * D), D // n + int(eps * D) + 1) for _ in range(n - 1)]
        u.append(D - sum(u))
        return u if all(abs(x / D - 1 / n) < eps for x in u) else None
    def edge(r):
        x = rng.randrange(max(0, int((r / k - eps) * D)), int((r / k + eps) * D) + 1)
        z = [rng.randrange(0, int(eps * D) + 1) for _ in range(n - 2)]
        ok = abs(x / D - r / k) < eps and all(t < eps * D for t in z)
        return [x, D - x - sum(z)] + z if ok else None
    B = [draw(centre)] + [draw(lambda: edge(r)) for r in range(k + 1)]
    def h(e):
        tot = 0
        for tail in (t for q in range(e + 1) for t in monos(n - 2, q)):
            m = e - sum(tail)
            iv = sorted((max(0, m - b[1]), min(b[0], m)) for b in B if divides(tail, b[2:]))
            last = -1
            for lo, hi in iv:
                lo = max(lo, last + 1)
                if hi >= lo: tot += hi - lo + 1; last = hi
        return tot
    need(all(any(a <= b[0] and d - a <= b[1] for b in B) for a in range(d + 1)), "edge not covered")
    need(h(d - 1) > h(d), "Hilbert function does not fall")

def hilbert(D, G):
    """h(d) for d<D and the least socle degree, three variables, ideal (G)+(x^D,y^D,z^D)."""
    by = {}
    for a, b, c in G: by.setdefault(c, []).append((a, b))
    def cut(f, c):
        for a, b in by.get(c, ()):
            for x in range(a, D):
                if f[x] > b: f[x] = b
                elif x > a: break
    f = [D] * D + [0]
    cut(f, 0)
    diff, s = [0] * (3 * D + 2), 3 * D
    for c in range(D):
        g = f[:]
        cut(g, c + 1)
        if c == D - 1: g = [0] * (D + 1)
        for a in range(D):
            if not f[a]: break
            diff[a + c] += 1
            diff[a + c + f[a]] -= 1
            if f[a] > f[a + 1] and f[a] > g[a]: s = min(s, a + c + f[a] - 1)
        f = g
    h, t = [], 0
    for x in diff: t += x; h.append(t)
    return h, s

def unimodal(h):
    fall = False
    for a, b in zip(h, h[1:]):
        if b < a: fall = True
        elif b > a and fall: return False
    return True

def sample(rng, D):
    p, N = 1 / D ** 2, math.comb(D + 3, 3)
    G, t = set(), -1
    while True:
        t += 1 + int(math.log(1 - rng.random()) / math.log1p(-p))
        if t >= N: break
        d = next_d = 0
        r = t
        lo, hi = 0, D
        while lo < hi:
            d = (lo + hi) // 2
            if math.comb(d + 3, 3) > r: hi = d
            else: lo = d + 1
        d = lo
        r -= math.comb(d + 2, 3)
        a = 0
        while r >= d - a + 1: r -= d - a + 1; a += 1
        if d: G.add((a, r, d - a - r))
    return G

def level_sample(rng, j):
    """Second model, n=3, p=1/2, D=D_j. Is the edge full, and does the Hilbert function fall?"""
    D = 3 * 2 ** ((j + 1) * (j + 2) // 2)
    row = [rng.getrandbits(D - a + 1) for a in range(D + 1)]
    for e in range(D, D - j - 2, -1):
        if e == D - j: h1, full = sum(r.bit_count() for r in row), all(row[a] >> (e - a) & 1 for a in range(e + 1))
        if e == D - j - 1: h0 = sum(r.bit_count() for r in row)
        row = [(row[a + 1] | row[a] >> 1 | row[a]) & ((1 << (e - a)) - 1) for a in range(e)]
    return full, h0 > h1

def main():
    if sys.argv[1:] == ["--control"]:
        rng = random.Random(1)
        for _ in range(200): first_model(rng, 10 ** 6)
        print("control passed, which is an error")
        return
    if len(sys.argv) != 3: raise SystemExit(__doc__)
    limit = float(sys.argv[1])
    if not (math.isfinite(limit) and limit > 0): raise SystemExit("SECONDS must be finite and positive")
    rng = random.Random(int(sys.argv[2]))
    K = [(5, 0, 0), (0, 5, 0), (2, 0, 1), (1, 1, 1), (0, 2, 1), (1, 0, 2), (0, 1, 2), (0, 0, 3)]
    need(hilbert(9, K)[0][:10] == [1, 3, 6, 4, 5, 4, 3, 2, 1, 0], "example in Section 3.5")
    n = [0] * 5
    end = time.monotonic() + limit / 2
    while time.monotonic() < end:
        n[1] += first_model(rng, 0); n[0] += 1
        if n[0] % 5 == 1: n[3] += lemma7(rng); n[2] += 1
        if n[0] % 20 == 1: configuration(rng); n[4] += 1
    need(min(n) > 0, "no completed case")
    print(f"{n[0]} random ideals, Lemma 6 applied {n[1]} times; {n[2]} cases of Lemma 7 with {n[3]} sets Q; "
          f"{n[4]} configurations of Section 4.2")
    sizes = [50, 100, 200, 400]
    for D in sizes:
        end, m, ob, nu = time.monotonic() + limit / 10, 0, 0, 0
        while time.monotonic() < end:
            G = sample(rng, D)
            h, s = hilbert(D, G)
            e = max(min([D] + [sum(g) for g in G if g[i] == 0]) for i in range(3))
            m += 1; ob += s + 1 < e; nu += not unimodal(h)
        need(m > 0, "no completed sample")
        print(f"n=3, p=1/D^2, D={D}: {m} samples, WLP excluded in {ob / m:.3f}, not unimodal in {nu / m:.3f}")
    for j in (1, 2):
        end, m, c = time.monotonic() + limit / 20, 0, 0
        while time.monotonic() < end:
            c += level_sample(rng, j) == (True, True); m += 1
        need(m > 0, "no completed level sample")
        print(f"level algebras, n=3, p=1/2, D={3 * 2 ** ((j + 1) * (j + 2) // 2)}: {m} samples, WLP excluded in {c / m:.3f}")
    print("no check failed")

main()
