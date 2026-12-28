#!/usr/bin/env python3
"""Checks for PROOF.md. They illustrate the proof and are not part of it.

  python3 check.py exact     exact rational identities used in Section 3
  python3 check.py case3     random tests of Case 3 of Lemma 5, with a control
  python3 check.py group     random subgroups built with Lemma 5, all of (G1)-(G3)
  python3 check.py quadrant  random tests of Lemma 6, with a control
Without an argument all four parts run. Needs numpy.
"""
import sys
from fractions import Fraction as F
from itertools import product
import numpy as np

R = 2 / 3**.5


def need(ok, text):
    if not ok:
        sys.exit("FAILED: " + text)


def exact():
    R2, n = F(4, 3), 0
    # Difference of the two sides of (3.8): degree at most 4 in h, delta, mu and 1 in t^2.
    for h, d, mu, t2 in product(range(5), range(5), range(5), range(2)):
        h, d, mu, t2 = map(F, (h, d, mu, t2))
        l12 = (1 - mu**2) / 4
        m = (h + mu * d) / 2
        n0 = R2 - m**2 - l12 * d**2
        left = (R2 - h**2) * (n0 - l12 * t2) - (F(2, 3) - h * m)**2
        w2 = R2 - h**2
        need(left == w2 - mu**2 * d**2 / 3 - w2 * (1 - mu**2) * (d**2 + t2) / 4, "(3.8)")
        n += 1
    # Lemma 4 at r = f(a), with b = B/sqrt3 and 3a^2 + B^2 = 4 (lines through (1,1)).
    for k in range(-60, 61):
        s = F(k, 7)
        x = -(6 + 2 * s) / (3 + s * s)
        a, B = 1 + x, 1 + s * x
        need(3 * a * a + B * B == 4, "conic")
        need(a * (a + B) / 2 - (3 * a - B) * B / 6 == F(2, 3), "Lemma 4")
        n += 1
    # Case 2: r^2 + a^2 = 1 + ra gives a perfect square (lines through (a,r) = (1,0)).
    for k in range(-60, 61):
        s = F(k, 7)
        x = (s - 2) / (1 - s + s * s)
        a, r = 1 + x, s * x
        need(a * a - a * r + r * r == 1, "second conic")
        need((R2 - r * r) * (R2 - a * a) == (F(2, 3) - r * a)**2, "Case 2")
        n += 1
    print("exact: ok,", n, "identities")


def heights(p, k):
    """Largest a with (a,v) in the span, |(a,v)| <= R and <p_i,(a,v)> >= k_i (one or two i)."""
    e0 = np.zeros(p.shape[1])
    e0[0] = 1
    cand = [R * e0]
    for rows in ([0], [1], [0, 1]) if len(p) == 2 else ([0],):
        A, b = p[rows], k[rows]
        c = np.linalg.lstsq(A, b, rcond=None)[0]
        g = e0 - A.T @ np.linalg.lstsq(A.T, e0, rcond=None)[0]
        if R * R - c @ c >= 0 and g @ g > 1e-18:
            cand.append(c + np.sqrt((R * R - c @ c) / (g @ g)) * g)
    good = [q for q in cand if (p @ q >= k - 1e-10).all()]
    return max(good, key=lambda q: q[0]) if good else None


def f(a):
    return a / 2 + np.sqrt(np.maximum(1 - .75 * a * a, 0))


def pairs(rng, count, slope):
    """Random data of Case 3. Vertical parts of d1-d2 have length at most slope*l."""
    done = 0
    while done < count:
        r1 = rng.random() / 3**.5 * rng.choice([1, .1])
        a1 = f(r1)
        lo, hi = max(r1, 1 - r1), a1 - r1
        if lo >= hi:
            continue
        r2 = lo + (hi - lo) * rng.random()**rng.choice([1, 3])
        h = r1 + r2
        l = max(1, r2 - r1) + (h - max(1, r2 - r1)) * rng.random()
        tlo, thi = np.sqrt(4 - l * l), slope * l
        if tlo > thi:
            continue
        t = tlo + (thi - tlo) * rng.choice([0, 1, rng.random()])
        # s1 - s2 = (t, 0); s1 = (x, y) with |s_i|^2 >= R^2 - r_i^2
        x = t * rng.uniform(-.5, 1.5)
        low = max(R * R - r1 * r1 - x * x, R * R - r2 * r2 - (x - t)**2, 0)
        y = np.sqrt(low) + rng.choice([0, 0, rng.exponential(.1)])
        done += 1
        yield r1, r2, h, np.array([[r1, x, y], [r2, x - t, y]])


def case3():
    rng = np.random.default_rng(3)
    gap = 9
    for r1, r2, h, p in pairs(rng, 20000, 3**.5):
        k = (4 - R * R - (p * p).sum(1)) / 2
        q = heights(p, k)
        need(q is not None and q[0] >= h - 1e-7, "claim in Case 3")
        gap = min(gap, q[0] - h)
        need((np.linalg.norm(p + q, axis=1) >= 2 - 1e-7).all(), "(i) in Case 3")
        if q[0] + r1 < R - 1e-9:
            need(abs(np.linalg.norm(p[0] + q) - 2) < 1e-6, "(ii) in Case 3")
    bad = 0
    for r1, r2, h, p in pairs(rng, 4000, 2.1):
        q = heights(p, (4 - R * R - (p * p).sum(1)) / 2)
        bad += q is None or q[0] < h - 1e-3
    need(bad > 0, "control without (G2) did not fail")
    print(f"case3: ok, 20000 samples, smallest a-h = {gap:.1e}; control without (G2) fails {bad} of 4000 times")


def step1(r, s):
    rho2 = r**2 + (s**2).sum(1)
    i = r.argmin()
    if r[i] >= R / 2:
        return 1, np.r_[R, np.zeros(s.shape[1])]
    low = f(r[i]) - r[i]
    others = np.flatnonzero((r < low - 1e-12) & (np.arange(len(r)) != i))
    need(len(others) <= 1, "two candidates for d2")
    idx = [i, *others]
    q = heights(np.c_[r[idx], s[idx]], (4 - R * R - rho2[idx]) / 2)
    need(q is not None and q[0] >= 1 - 1e-9, "Step 1")
    return 1 + len(idx), q


def group():
    cases, built = [0, 0, 0], 0
    for seed in range(60):
        rng = np.random.default_rng(seed)
        dim = int(rng.choice([1, 2, 3]))
        rank, m = 5, 6          # the first m coordinates are the l_1 part
        G = np.zeros((0, m + dim))
        while len(G) < rank:
            k = len(G)
            D = np.array(list(product(range(-3, 4), repeat=k)), float) @ G if k else np.zeros((1, m + dim))
            for _ in range(400):
                base = rng.integers(-1, 2, k) @ G if k else D[0]
                Q = base.copy()
                Q[rng.integers(0, max(k, 1))] += rng.normal() * rng.choice([0, .1, .5, 1])
                u = rng.normal(size=dim)
                Q[m:] += u / np.linalg.norm(u) * R * (1 + rng.choice([0, 0, .1, .4]) * rng.random()) * rng.choice([1, 1, .6])
                Q[k:m] = 0
                r, s = np.abs(D[:, :m] - Q[:m]).sum(1), Q[m:] - D[:, m:]
                if (r**2 + (s**2).sum(1)).min() >= R * R - 1e-12:
                    break
            else:
                break
            c, q = step1(r, s)
            cases[c - 1] += 1
            P = Q.copy()
            P[k] = q[0]
            P[m:] += q[1:]
            G = np.vstack([G, P])
            built += 1
        co = np.array(list(product(range(-2, 3), repeat=len(G))), float)
        co = co[np.abs(co).sum(1) > 0]
        D = co @ G
        y, z = np.abs(D[:, :m]).sum(1), np.linalg.norm(D[:, m:], axis=1)
        need((y**2 + z**2 >= 4 - 1e-6).all() and (y >= 1 - 1e-6).all(), "(G1)")
        need(((y >= R - 1e-6) | (z <= 3**.5 * y + 1e-6)).all(), "(G2)")
        near = D[y < 2]
        yn = y[y < 2]
        for a, ya in zip(near, yn):     # (G3) for 0, a, b: only small first parts matter
            L = ya + yn + np.abs(near[:, :m] - a[:m]).sum(1)
            need((L[np.abs(near - a).sum(1) > 1e-9] >= 4 - 1e-6).all(), "(G3)")
    need(min(cases) > 0, "some case never occurred")
    print("group: ok,", built, "extensions, Cases 1, 2, 3 occurred", cases, "times")


def quadrant():
    rng = np.random.default_rng(5)
    th = np.linspace(0, np.pi / 2, 1501)
    out = []
    for name, N in (("p=1.5", lambda x: (np.abs(x)**1.5).sum(-1)**(1 / 1.5)),
                    ("p=2", lambda x: np.sqrt((x**2).sum(-1))),
                    ("p=4", lambda x: (np.abs(x)**4).sum(-1)**.25),
                    ("max", lambda x: np.abs(x).max(-1)),
                    ("octagon", lambda x: np.maximum(np.abs(x).max(-1), np.abs(x).sum(-1) / 2**.5))):
        S = np.c_[np.cos(th), np.sin(th)]
        S /= N(S)[:, None]
        for sep in (2, 1.8):
            worst = 9
            for _ in range(120):
                fam = []
                for _ in range(25):
                    u = S[rng.integers(len(S))] * (1 + rng.exponential(.3))
                    if fam and rng.random() < .5:       # push to the boundary of the condition
                        g = np.linspace(1, 3, 120)[:, None] * u
                        ok = (N(g[:, None] + np.array(fam)[None]) >= sep).all(1)
                        if not ok.any():
                            continue
                        u = g[ok.argmax()]
                    if all(N(u + v) >= sep for v in fam):
                        fam.append(u)
                worst = min(worst, N(np.array(fam)[None] + S[:, None]).min(1).max())
            if sep == 2:
                need(worst >= 2 - 3e-3, "Lemma 6, " + name)     # grid error is below 3e-3
                a = worst
            else:
                # For the maximum norm q = (1,1) always works, so there the control cannot fail.
                need(name == "max" or worst < 2 - 2e-2, "control for Lemma 6, " + name)
        out.append(f"{name} {a:.4f} (control {worst:.3f})")
    print("quadrant: ok, smallest best value of min N(p_i+q):", "; ".join(out))


if __name__ == "__main__":
    parts = dict(exact=exact, case3=case3, group=group, quadrant=quadrant)
    for name in sys.argv[1:] or parts:
        parts[name]()
