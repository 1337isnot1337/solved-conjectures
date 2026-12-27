"""Exact finite calculation for the companion uniform bound. Python 3.10+.

Use the sibling check_layers.py and the same fourteen public text tables.
This checks the transfer and the direct finite witnesses, not the cited
uniform starting theorem of Silver.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from itertools import accumulate
from math import gcd, prod
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if sha256((HERE / "check_layers.py").read_bytes()).hexdigest() != "03cccdc08fd70626496507ff17ec072c0f7cb4cdac753b3deece2488ce60c18e":
    raise ValueError("unexpected layer certificate")
sys.path.insert(0, str(HERE))
import check_layers as layer

check = layer.check
RHO = Q(8, 35)
ERROR = Q(53, 35)
OLD_CAP = 51_018_336
START = 1_787_820
MIDDLE = 640_000
TAIL = 80_000_000
RES = [0] + list(accumulate(int(gcd(a, 210) == 1) for a in range(1, 211)))
UNITS = [a for a in range(1, 211) if gcd(a, 210) == 1]


def C(z):
    return 48 * (z // 210) + RES[z % 210]


def menus(root):
    original, enlarged = {}, {}
    number = 0
    for t, g, s, rule in layer.ordinary(root):
        number += 1
        check(s > 0 and all(layer.label(v) == 1 and v % 7**s for v in rule), "span")
        original[t, s] = max(original.get((t, s), 0), g)
        enlarged[t, s] = max(enlarged.get((t, s), 0), g)
        for i, (x, _) in enumerate(layer.extensions(t, rule), 1):
            enlarged[x, s] = max(enlarged.get((x, s), 0), g+i)
    check(number == 351 and max(t for t, s in original) == OLD_CAP, "ordinary inputs")
    old = layer.jumps(original, OLD_CAP)
    new = layer.jumps(enlarged, layer.CAP)
    check((len(old), len(new)) == (341, 993), "jump counts")
    check(all(x <= y for x, y in zip(new, old)), "dominance")
    check(sum(Q(1, v) for v in old) < Q(1, 20), "ordinary upper bound")
    diff = Counter(new)
    diff.subtract(old)
    delta = sorted((v, d) for v, d in diff.items() if d)
    check(delta[0][0] == 155520, "first change")
    records, primes = layer.windows(root, old)
    check(all(624 <= a < b <= 4320 * min(H) and 1 <= w <= 2
              for a, b, H, w in records), "reservations")
    check(4320 * 89 < 3 * 155520 and Q(1, 20) + Q(136, 624) < Q(1, 3), "separation")
    return new, delta, records, primes


def transfer(delta):
    check(RES[-1] == len(UNITS) == 48, "residue count")
    check(all(max(c - RHO*i, RHO*(i+1) - c) <= ERROR
              for i, c in enumerate(RES[:-1])), "discrepancy")
    slope = RHO * sum(Q(d, v) for v, d in delta)
    mass = sum(abs(d) for v, d in delta)
    check(slope > Q(1455, 10**9) and mass == 682, "density gain")
    check((89*slope-Q(1, 8799))*TAIL > 1 + mass*ERROR, "tail")
    # A threshold v adds d for each coprime c as soon as 89h >= vc.
    changes = Counter()
    for v, d in delta:
        bound = (89 * (TAIL-1)) // v
        for residue in UNITS:
            for c in range(residue, bound+1, 210):
                changes[(c*v+88)//89] += d
    first = START//88+1
    endpoints = sorted(set(changes) | {first, MIDDLE, TAIL})
    bonus = intervals = 0
    for a, b in zip(endpoints, endpoints[1:]):
        bonus += changes[a]
        if a < first:
            continue
        if a in (first, MIDDLE):
            check(bonus == sum(d*C(89*a//v) for v, d in delta), "event count")
        # At n=88h+87 the desired improvement over h is largest.
        h = b-1
        check(bonus >= (6*h+87000)//87994, "uniform fallback")
        if a >= MIDDLE:
            check(bonus >= (h+8700)//8799, "upper range")
        intervals += 1
    print("transfer intervals", intervals, "variation", mass,
          "slope x 10^12 floor", int(slope*10**12), flush=True)


def direct_function(new, records, primes, top):
    # One tier suffices here. Retain every feasible scale up to top/624.
    m = top // 624
    D = layer.sweep(set(primes), m, records)
    check(top < 624 * (m+1) and D[0][0] >= 624, "sweep boundary")
    xs = [x for x, _ in D]
    values = [0] + list(accumulate(d for _, d in D))
    check(min(values) >= 0 and values[-1] == 0, "extra weight")
    wheel = 210 * prod(primes)
    roots = [r for r in range(1, m+1) if gcd(r, wheel) == 1]
    counts = [bisect_right(roots, z) for z in range(m+1)]
    split = 150000
    short = [(v, d) for v, d in D if v <= split]

    def saving(N, audit=False):
        check(0 < N <= top, "budget")
        ordinary = sum(C(N//t) for t in new[:bisect_right(new, N)])
        # Small roots use point values. Above N/split, only short jumps can contribute.
        limit = counts[N//split]
        extra = sum(values[bisect_right(xs, N//r)] for r in roots[:limit])
        for v, d in short:
            if v > N:
                break
            extra += d*(counts[N//v]-limit)
        if audit:
            check(extra == sum(d*counts[N//v] for v, d in D if v <= N), "split")
        return ordinary + extra
    return saving


def direct(new, records, primes):
    end = 88 * MIDDLE - 1
    last = 100*end//8799
    saving = direct_function(new, records, primes, end+last)
    start_budget = START + START//88
    check(saving(start_budget, True) >= START//88+2, "initial block")
    for N in (1, 623, 624, 149999, 150000, 150001, end+last):
        saving(N, True)
    # Strictly increasing n where a new required saving h is first met.
    h = 100*START//8799
    count = 0
    missed = []
    while h <= last:
        n = max(START, (8799*h+99)//100)
        check(n <= end and 100*n//8799 == h, "block start")
        k = saving(n+h)
        count += 1
        if k < h:
            missed.append((h, k))
        h = max(k, h)+1
    print("direct checks", count, "last block", last, "misses", len(missed),
          "last misses", missed[-4:], flush=True)
    check(missed == [(20341, 20340)], "small range")
    budget = 1_789_805 + 20_341
    check((8799*20341+99)//100 == 1_789_805, "exception start")
    check(saving(budget-1, True) >= 20340, "short block")
    check(saving(budget+14, True) >= 20341, "end of short block")
    check(1_789_818 * 100000 < 20_341 * 8799066, "remaining sizes")
    print("denominator 87.99066 from 1787820 and 87.99 from 1789819")


def main(root):
    layer.controls()
    new, delta, records, primes = menus(root)
    transfer(delta)
    direct(new, records, primes)
    print("PASS")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path)
    arg = cli.parse_args()
    if arg.data is not None:
        check(arg.data.is_absolute(), "supply an absolute data directory")
    main(arg.data)
