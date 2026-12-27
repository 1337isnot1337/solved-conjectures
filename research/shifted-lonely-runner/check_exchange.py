"""A local exchange for the shifted runner. Python 3.10+, exact arithmetic.

Run with the three sibling checkers and Silver's fourteen pinned data files.
Use --data /absolute/path/to/repro/shifted_88 for offline verification.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, gcd, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if sha256((HERE / "check_tail.py").read_bytes()).hexdigest() != "2116fe1823265f8a2a62c3287a76c83019ec941a6632ef80f71c0d3b446e2f8f":
    raise ValueError("unexpected tail checker")
sys.path.insert(0, str(HERE))
import check_tail as tail

uni, layer, check = tail.uni, tail.layer, tail.check
LEFT, RIGHT = 864, 880
AVOID = (11, 17, 899)
UNIT = 10000
FIRST, LIMIT = 879400, 880000
SPLIT = 640000


def rule(root):
    # Third entry in shifted/rules.txt. Keep precisely label 1.
    row = list(layer.table(root, "rules"))[2]
    t, g, _, old = next(layer.parse([row]))
    check((t, g) == (880, 11), "source record")
    local = {v: p for v, p in old.items() if layer.label(v) == 1}
    check(243 not in local and not layer.covered(324, local), "control")
    local[243] = (1, 0)
    check(layer.gain(local) == 10 and len(local) == 85, "saving")
    check(sum(p is None for p in local.values()) == 27, "deletions")
    check(max(v for v in local if v % 2 == 0) == 2*LEFT, "budget")
    for q, p in local.items():
        check(layer.label(q) == 1, "foreign label")
        if q % 2 == 0:
            check(q % 4 == 0 and layer.covered(q, local), ("coverage", q))
        else:
            check(p is not None, "odd deletion")
    wrong = dict(local)
    wrong[243] = (3, 0)
    check(not layer.covered(324, wrong), "wrong residue accepted")
    print("exchange rule", len(local), "speeds, net", layer.gain(local), flush=True)


def conflicts(new, records):
    check(bisect_right(new, LEFT) == bisect_right(new, RIGHT-1) == 9,
          "ordinary saving")
    check(new[0] == 96 and RIGHT <= 11*new[0], "secondary labels")
    paired = (624, 1056, (11, 13, 143), 1)
    check(paired in records, "required pair")
    labels = (1, 11, 13, 143)
    check(all(RIGHT*a <= LEFT*b for a, b in zip(labels, labels[1:])),
          "cross-scale conflict")
    # If q*d=h*c and x=N/d, then h/gcd(q,h) divides d and N/c=x*h/q.
    hits = Counter()
    for q in (1, 13, 143):
        for a, b, H, w in records:
            for h in H:
                if max(LEFT*h, a*q) >= min(RIGHT*h, b*q):
                    continue
                e = h//gcd(q, h)
                hits[q, e] += 1
                if any(e % z == 0 for z in AVOID):
                    continue
                check(e == 1 and q == h, "external conflict")
                if q == 1:
                    check(w == 1 and H in ((1, 11), (1, 11, 17)),
                          "wrong primary replacement")
                else:
                    check((a, b, H, w) == paired, "wrong secondary conflict")
    print("intersections", sorted(hits.items()), flush=True)


def terms():
    coeff = {1: 1}
    for p in AVOID:
        check(all(gcd(p, q) == 1 for q in (210, *coeff)), "sieve factors")
        coeff.update({p*q: -s for q, s in list(coeff.items())})
    return [(a*q, d*s) for q, s in coeff.items()
            for a, d in ((LEFT, 1), (RIGHT, -1))]


def count(N, inc):
    return sum(d*uni.C(N//v) for v, d in inc)


def density(inc):
    rho = uni.RHO * sum(Q(d, v) for v, d in inc)
    check(rho == uni.RHO * prod(Q(p-1, p) for p in AVOID) *
          (Q(1, LEFT) - Q(1, RIGHT)), "density")
    # Use only the published lower bound for the old seed density.
    upper = 1/(1/Q("88.94423") + rho) - 1
    check(upper < Q("87.91172"), "limiting reciprocal")
    print("increment", rho, "reciprocal upper bound", upper, flush=True)


def long_range(new, records, inc):
    coeff = tail.auxiliary(records)
    for t in new:
        coeff[t] = coeff.get(t, 0) + 1
    keep, loss = tail.summarize(coeff, tail.CUT)
    # Keep all terms of the exchange exactly, including the large divisors.
    slope = uni.RHO * (sum(Q(d*y, x) for x, y, d in keep) +
                       sum(Q(d, v) for v, d in inc)) - Q(loss, tail.UNIT)
    mass = sum(abs(d) for x, y, d in keep) + sum(abs(d) for _, d in inc)
    margin = slope * (1 + Q(FIRST, UNIT)) - 1
    check(margin > 0, "no positive margin")
    end = ceil(uni.ERROR * mass / margin)
    check(end > SPLIT and end*margin >= uni.ERROR*mass, "cutoff")
    print("seed slope x 10^15", int(slope*10**15), "variation", mass,
          "first tail saving", end, flush=True)

    def lower(N):
        n = count(N, inc) - N*loss//tail.UNIT
        for x, y, d in keep:
            t = N*y//x
            if t == 0:
                break
            n += d*uni.C(t)
        return n
    return lower, end


def scan(lower, start, stop, u):
    # A witness for k at budget N carries through every saving up to s.
    # Weakening the target later cannot invalidate an earlier witness.
    k, calls, misses = start, 0, 0
    while k < stop:
        n = max(uni.START, (u*k+UNIT-1)//UNIT)
        s = lower(n+k)
        calls += 1
        if s < k:
            if misses == 0:
                print("first shortage", u, n, k, s, flush=True)
            misses += 1
            u += 1
            check(u <= LIMIT, ("no bound", n, k, s))
            continue
        k = s+1
    print("interval", start, stop, "evaluations", calls, "increments", misses,
          "numerator", u, flush=True)
    return u


def main(root):
    layer.controls()
    tail.controls()
    check(uni.RES[-1] == 48 and all(
        max(c-uni.RHO*i, uni.RHO*(i+1)-c) <= uni.ERROR
        for i, c in enumerate(uni.RES[:-1])), "discrepancy")
    rule(root)
    new, _, records, primes = uni.menus(root)
    conflicts(new, records)
    inc = terms()
    density(inc)
    start = uni.START*UNIT//LIMIT
    top = max(uni.START, (LIMIT*SPLIT+UNIT-1)//UNIT) + SPLIT
    base = uni.direct_function(new, records, primes, top)
    x = 1789805 + 20341
    extra = count(x, inc)
    check(extra == 9 and base(x, True) == 20340, "short block")
    print("budget", x, "saving", base(x)+extra, flush=True)
    u = scan(lambda N: base(N) + count(N, inc), start, SPLIT, FIRST)
    del base
    lower, end = long_range(new, records, inc)
    u = scan(lower, SPLIT, end, u)
    print("uniform denominator", Q(u, UNIT), "from", uni.START, flush=True)
    print("PASS")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path)
    args = parser.parse_args()
    if args.data is not None:
        check(args.data.is_absolute(), "supply an absolute data directory")
    main(args.data)
