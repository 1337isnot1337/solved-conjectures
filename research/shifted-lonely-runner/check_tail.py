"""Finite shifted-runner bound from the tables alone. Python 3.10+.

This is an alternative to citing the output of Silver's numerical scan.
Required siblings: check_uniform.py and check_layers.py. --data has the
same meaning as in both. No solver, third-party library or float arithmetic.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
from hashlib import sha256
from math import ceil, gcd
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
if sha256((HERE / "check_uniform.py").read_bytes()).hexdigest() != "276ea033c99acec6e2be6708863394c6e7f161a187c0a7c850f887fac45a57e5":
    raise ValueError("unexpected uniform checker")
sys.path.insert(0, str(HERE))
import check_uniform as uni

layer = uni.layer
check = layer.check
PRIMES = (11, 13, 17, 19, 23, 29, 31, 41, 43)
LIMIT = 350_000
CUT = 30_000_000
START = 88 * uni.MIDDLE
UNIT = 10**21


def supported(h):
    for p in PRIMES:
        while h % p == 0:
            h //= p
    return h == 1


def blocked_pieces(window, earlier):
    """For scale c, cut the interval at all possible conflicts on cH."""
    a, b, H, _ = window
    cuts = {Q(a), Q(b)}
    bans = set()
    for i, (u, v, F, _) in enumerate([*earlier, window]):
        for h in H:
            for f in F:
                # Within this window the larger conflicting scale wins.
                if i == len(earlier) and h <= f:
                    continue
                x, y = max(Q(a), Q(u*h, f)), min(Q(b), Q(v*h, f))
                if x < y:
                    cuts.update((x, y))
                    bans.add((x, y, f//gcd(f, h)))
    points = sorted(cuts)
    for x, y in zip(points, points[1:]):
        divisors = {e for left, right, e in bans if left <= x < right}
        if 1 in divisors:
            continue
        # Supersets of a forbidden set need not be forbidden twice.
        minimal = sorted(e for e in divisors
                         if not any(e != d and e % d == 0 for d in divisors))
        check(all(gcd(e, 210) == 1 for e in minimal), "nonunit")
        yield x, y, minimal


def auxiliary(records):
    """Return signed C(N/v) coefficients giving a lower bound for helpers."""
    core = [r for r in records if all(map(supported, r[2]))]
    outside = [r for r in records if not all(map(supported, r[2]))]
    check((len(core), len(outside)) == (54, 17), "window classes")
    scales = layer.smooth(PRIMES, LIMIT)
    placements = [(a*s, b*s, tuple(s*h for h in H), w)
                  for a, b, H, w in core for s in scales]
    jumps = layer.allocate(placements, max(b for _, b, _, _ in placements))
    check(sum(d for v, d in jumps) == 0, "unclosed sweep")
    coeff = dict(jumps)
    check(len(coeff) == len(jumps), "duplicate jump")
    # Remove prime divisors from the allowed root count by inclusion-exclusion.
    for p in PRIMES:
        previous = coeff
        coeff = previous.copy()
        for v, d in previous.items():
            x = p*v
            value = coeff.get(x, 0) - d
            if value:
                coeff[x] = value
            else:
                coeff.pop(x, None)
    earlier = list(core)
    pieces = 0
    late = Counter()
    for record in outside:
        w = record[3]
        for a, b, bans in blocked_pieces(record, earlier):
            pieces += 1
            late[a] += w
            late[b] -= w
            for e in bans:
                late[a*e] -= w
                late[b*e] += w
        earlier.append(record)
    for v, d in late.items():
        if d:
            coeff[v] = coeff.get(v, 0) + d
    print("core", len(scales), "intervals", len(placements), "jumps", len(jumps),
          "pieces", pieces, "entries", len(coeff), flush=True)
    return coeff


def summarize(coeff, cutoff):
    # C is nondecreasing. Pair later negative jumps with earlier positives.
    # Bound each unpaired negative coefficient by rounding its cost upwards.
    keep, balance, loss = [], 0, 0
    for v in sorted(coeff):
        d = coeff[v]
        if not d:
            continue
        if v <= cutoff:
            keep.append((v.numerator, v.denominator, d))
        else:
            balance += d
            if balance < 0:
                loss += (-balance*UNIT*v.denominator + v.numerator-1)//v.numerator
                balance = 0
    return keep, loss


def estimates(keep, loss):
    slope = uni.RHO * sum(Q(d*y, x) for x, y, d in keep) - Q(loss, UNIT)
    mass = sum(abs(d) for x, y, d in keep)
    gap = slope - Q(100, 8899)
    print("kept", len(keep), "mass", mass, "loss", loss,
          "seed x 10^15", int(slope*10**15), flush=True)
    check(gap > 0, "density margin")
    end = ceil(uni.ERROR * mass / gap)
    check(end*gap >= uni.ERROR * mass, "cutoff")
    return end


def bridge(keep, loss, end):
    """Cover all n with START <= n < end by retuning one schedule per block."""
    def lower(N):
        value = 0
        for x, y, d in keep:
            t = N*y//x
            if not t:
                break
            value += d*uni.C(t)
        return value - (N*loss//UNIT)

    first = k = 100*START//8799
    last = 100*(end-1)//8799
    checked = 0
    while k <= last:
        n = max(START, (8799*k + 99)//100)
        check(n < end and 100*n//8799 == k, "block start")
        s = lower(n+k)
        if s < k:
            print("short", n, k, s, flush=True)
            raise ValueError("bridge")
        k = s+1
        checked += 1
    print("bridge", checked, "first", first, "last", last, "end", end, flush=True)


def controls():
    # Touching endpoints do not collide.
    sample = (10, 20, (1,), 1)
    check(list(blocked_pieces(sample, [(20, 30, (1,), 1)])) ==
          [(10, 20, [])], "touching")
    check(not list(blocked_pieces(sample, [sample])), "same label")
    check(list(blocked_pieces(sample, [(110, 165, (11,), 1)])) ==
          [(10, 15, [11]), (15, 20, [])], "proper divisor")
    check(list(blocked_pieces((10, 200, (1, 11), 1), [])) ==
          [(Q(200, 11), 200, [])], "self conflict")
    # A later positive jump cannot cancel an earlier negative jump.
    check(summarize({3: 1, 5: -2, 6: 1}, 1) == ([], UNIT//5), "tail pairing")
    check(summarize({Q(7, 3): -1}, 1) == ([], (3*UNIT+6)//7), "rounding")


def main(root):
    controls()
    layer.controls()
    check(uni.RES[-1] == 48 and all(
        max(c-uni.RHO*i, uni.RHO*(i+1)-c) <= uni.ERROR
        for i, c in enumerate(uni.RES[:-1])), "discrepancy")
    new, _, records, primes = uni.menus(root)
    coeff = auxiliary(records)
    for t in new:
        coeff[t] = coeff.get(t, 0) + 1
    keep, loss = summarize(coeff, CUT)
    del coeff
    end = estimates(keep, loss)
    bridge(keep, loss, end)
    uni.direct(new, records, primes)
    print("PASS")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path)
    args = parser.parse_args()
    if args.data is not None:
        check(args.data.is_absolute(), "supply an absolute data directory")
    main(args.data)
