#!/usr/bin/env python3
"""Exact singleton and endpoint certificate for every minimum proper colouring of K43."""
import argparse
from collections import defaultdict
from fractions import Fraction as F
from functools import cache
from math import comb, factorial, prod
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

REVISION = "94729409d8ef452d4998e4e6e83ae3c95839bf37"
N, T, W = 43, 14, 903
UNIT = 10**8
P1 = F(T, comb(N, 3))
P2 = P1 * F(T-1, comb(N-3, 3))


@cache
def components(s, special, groups):
    """Expose a main component and, only for easy sources, a second component."""
    total = T-s
    endpoints = sum(g.ends for g in groups)
    denom = cm.completions(endpoints, total)
    result = defaultdict(F)
    if not denom:
        return result

    def choices(free, available, limit):
        mask = available
        while True:
            take = [g for i, g in enumerate(groups) if mask >> i & 1]
            flags = sum(g.flags for g in take)
            marked = sum(g.planted for g in take)
            ends = tuple(g.ends for g in take)
            for j in range(max(1, marked), limit//2 + 1):
                u = j-marked
                if (j == 1 and flags == 1) or u > free:
                    continue
                ways = comb(free, u) * cm.connected(u, ends, True)
                if ways:
                    yield (mask, j, marked, sum(ends), ways, flags)
            if not mask:
                break
            mask = (mask-1) & available

    all_groups = (1 << len(groups))-1
    for mask, j, hit, ends, ways, flags in choices(total, all_groups, T):
        left, free = endpoints-ends, total-j+hit
        if flags >= 2 and j <= 3:
            for _, a, b, e, count, _ in choices(free, all_groups ^ mask, T-j):
                num = ways * count * cm.completions(left-e, free-a+b)
                result[j+a, hit+b] += F(num, denom*(1+(2*a == T-j)))
        else:
            num = ways * (1+special) * cm.completions(left, free)
            result[j, hit] += F(num, denom*(1+(2*j == T)))
    return result


def marked_rows(s):
    cells, signatures = cm.signatures(s)
    for signature, ends in signatures:
        row = defaultdict(F)
        for rest, edges, probability in cm.draw_reserved(N, s, cells, signature, ends):
            special, groups = cm.contracted(rest, edges, s, 1)
            for key, weight in components(s, special, groups).items():
                row[key] += probability * weight
        yield signature, row


# Dual prices for weights with two planted inside blocks, j=3 through 8.
# All are in units of 10^-10. The final three entries price identities.
PRICES = (
    (12, 15444015, 231660232, 29979559, 464228935, 29979559, 217124688, 908471, 30888031, 478764479, 29979559, -21127, 21127, 0),
    (1360670, 35631864, 0, 72201505, 0, 28598536, 0, 11495095, 5003920, 36166690, 5941697, -234444, 219621, 120715),
    (1739396, 15225298, 0, 30900284, 22152835, 12926329, 0, 12855907, 9886196, 35250955, 7759019, -245701, 203796, 107127),
    (2625513, 10762735, 0, 22672629, 0, 8343512, 0, 14449396, 998460, 9206459, 1011799, -303132, 221607, 124143),
    (1835759, 3835839, 0, 7883628, 0, 3348673, 0, 8809717, 927276, 3009792, 224998, -191276, 123217, 64073),
    (30235, 246315, 0, 336956, 1216781, 283110, 0, 368652, 41759, 1686699, 265363, -5967, 4562, 471),
)


def features(a, b, r):
    plain, edge, root = a == (0, 0), a == (0, 1), a == (1, 0)
    return (1, plain*comb(r, 2), plain*comb(r, 3), edge*r, edge*r*b[0],
            edge*(b == (0, 1)), edge*r*(a == b), root, root*r,
            root*comb(r, 2), root*(b == (0, 1)), N*a[0]-3, N*a[1]-3, N*r-9)


def population(m):
    u, v = 3*m-W, (N-6)*m+W
    return (N*m*(m+8)-9*m*m, 9*v, v, 63*u, 3*u, 38*u, 21*u,
            (m-1)*u, 126*u, 3*u, 38*u, 0, 0, 0)


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def charts():
    base = next(marked_rows(0))[1]
    masses = {j: N*w for (j, _), w in base.items() if w}
    if set(masses) != set(range(2, 9)):
        raise ValueError("unexpected component sizes")
    first = {(a, i): row for (_, a, i), row in marked_rows(1)}
    checks = 0
    for (_, a, b, i, r, k), row in marked_rows(2):
        f = features((a, i), (b, k), r)
        g = features((b, k), (a, i), r)
        for j, price in enumerate(PRICES, 3):
            val = F(dot(price, f)+dot(price, g), 2*10**10)
            if min(price[:11]) < 0 or val < row[j, 2]:
                raise ArithmeticError((a, b, i, r, k, j, val, row[j, 2]))
            checks += 1
    if checks != 144:
        raise ValueError("incomplete pair chart")
    print("Pair inequalities checked", checks, flush=True)
    return masses, first


def tables(work, src):
    exe = work/"avoid"
    subprocess.run([os.environ.get("CXX", "g++"), "-std=c++20", "-O2",
                    "-fsanitize=undefined", "-fno-sanitize-recover=all",
                    src/"avoidance.cpp", "-o", exe], check=True)
    result = {}
    for q in [N, *range(3, N, 3)]:
        out = subprocess.check_output([exe, "43", "1", str(q), "--design", "301", "903"],
                                      text=True)
        rows = (map(int, line.split()) for line in out.splitlines())
        result[q] = {i: low if q == N else high for i, low, high in rows if low <= high}
    return result


def envelope(tab, m, blocks):
    """Upper concave hull of the exterior avoidance caps, with abscissa v."""
    q = 3*blocks
    a, b = cm.distinct_interval(N, 1, N, W, m, q)
    hull = []
    for v in range(a, b+1):
        if v not in tab[q]:
            continue
        p = tab[q][v]
        while len(hull) >= 2:
            x, y = hull[-2]
            u, w = hull[-1]
            if (w-y)*(v-u) > (p-w)*(u-x):
                break
            hull.pop()
        hull.append((v, p))
    if not hull:
        raise ValueError((q, m, a, b))
    top = max(h for _, h in hull)
    vmax = hull[-1][0]

    def upper(mass, moment):
        # Remove hull segments of positive slope for a lower bound on the mean.
        value = mass*top
        for (x, y), (u, w) in zip(hull, hull[1:]):
            if w < y:
                value = min(value, mass*y + (moment-mass*x)*F(w-y, u-x))
        return value/UNIT

    return F(top, UNIT), vmax, upper


def charge(m, regions, masses, first):
    total = F(0)
    for j, mass in masses.items():
        inside = outside = F(0)
        for (a, i), row in first.items():
            count = W if a and i else 3*m-W if a or i else (N-6)*m+W
            inside += P1*count*row[j, 1]
            outside += P1*count*row[j, 0]
        hit = inside/j
        if j >= 3:
            pairs = P2*F(dot(PRICES[j-3], population(m)), 10**10)
            hit = max(hit, inside-pairs/2)
        _, vmax, upper = regions[T-j]
        moment = outside*comb(3*(T-j)-1, 2)
        total += upper(mass-hit, moment-vmax*hit)
    return total

# On a hard far side of size j, test d of its blocks for singleton marks.
SAMPLES = dict(enumerate((1, 2, 2, 3, 4, 5, 6, 6, 7), 2))
GRID = 10**12


def up(value):
    return -((-value*GRID)//1)


@cache
def partitions(k):
    return factorial(3*k)//(6**k*factorial(k))


@cache
def marked(k, d):
    return prod(min(F(1), F(3, 3*i-2)) for i in range(k, k-d, -1))


@cache
def one_block(k, r):
    """Upper probability for a source using one prescribed unmarked triple."""
    q = 3*k
    if r == 2:
        ways = 3 + 3*((q-1)//2)
    else:
        ways = 33*((q-4)//2) + 6*comb((q-2)//2, 2)
    return min(F(1), F(ways*partitions(k-r+1)*partitions(r-1), partitions(k)))


def singleton_terms(m, cap, squares):
    # The bound is affine in the mean number of ordinary squares.
    labels = 840-F(3*m-W, N)
    distinct = (2*labels + 840 - F(8*W, 3*N)*squares)/3
    cost = F(0)
    for j, d in SAMPLES.items():
        b = 3*j//2
        p2, p3 = F(comb(b, 2), comb(20, 2)), F(comb(b, 3), comb(20, 3))
        incidence = (3+3*(j % 2))*distinct-labels
        eligible = 39*distinct*p3 + incidence*(p2-p3)
        psi = eligible*comb(20, b)*partitions(j)*partitions(T-j)/(comb(3*j, 3)*partitions(T))
        cost += psi*marked(j-1, d-1)*cap[T-j]
        for r in (2, 3):
            cost += psi*d*marked(j-1, j-2)*one_block(T-j, r)*cap[T-j-r+1]
    return cost


@cache
def placements(e, j, r, h, mate, last):
    """Choose the second side and x given the first side's cyclic support data."""
    a, b = 3*j+e, 3*r+1
    alpha, beta = a % 2, b % 2
    s = (a+alpha)//2
    inner = h - (alpha+mate == 2)
    cross = 2*(s-h) - (alpha+mate == 1)
    outer = 22-2*s+h - (alpha+mate == 0)
    category = alpha+last
    counts = (outer, cross, inner)
    result = defaultdict(int)
    for u in range(min(inner, b//2)+1):
        for v in range(1, min(cross, b//2-u)+1):
            w = b//2-u-v
            size = 2*u+v+beta*mate
            l, rem = divmod(size, 3)
            if w > outer or rem != e:
                continue
            if (e and l >= min(j, r)) or (not e and l < 2):
                continue
            ways = comb(inner, u)*comb(cross, v)*comb(outer, w)
            selected = ways*(w, v, u)[category]//counts[category]
            for other, mult in enumerate((ways-selected, selected)):
                if not mult:
                    continue
                if e:
                    choices = size - beta*mate - alpha*other
                else:
                    choices = b-size - beta*(1-mate) - (1-alpha)*other
                if v == 1 and (l if e else r-l) and not (other and category == 1 and alpha == e):
                    choices -= 1
                if choices < 0:
                    raise ArithmeticError("negative x count")
                if not e and j-l == 1:
                    choices = min(choices, 3)
                result[l] += mult*choices
    return result


def coefficient(e, j, r, l):
    slots = l, j-l, r-l, T-j-r+l
    base = F((N-1)*prod(partitions(i) for i in slots), partitions(T))
    if e:
        return base/2
    d = SAMPLES[j]
    return base * marked(j-l, j-l) * (1-F(comb(j-l, d), comb(j, d)))


def cycle_table():
    from cut_transfer import rooted
    from joint_transfers import supports
    keys = [(e, j, r, l) for e in (0, 1) for j in ((2, 3) if e else SAMPLES)
            for r in (2, 3) for l in (range(min(j, r)) if e else range(2, min(j, r)+1))]
    scale = [coefficient(*key) for key in keys]
    rows = []
    for parts in rooted(22):
        counts = defaultdict(int)
        for (s, h, alpha, mate, last), freq in supports(parts).items():
            j, e = divmod(2*s-alpha, 3)
            if not ((e == 0 and j in SAMPLES) or (e == 1 and j in (2, 3))):
                continue
            for r in (2, 3):
                for l, ways in placements(e, j, r, h, mate, last).items():
                    counts[e, j, r, l] += freq*ways
        costs = tuple(up(k*counts[key]) for key, k in zip(keys, scale, strict=True))
        rows.append((parts[0] == 2, parts[1:].count(2), costs))
    if len(rows) != 627:
        raise ValueError("incomplete cycle census")
    print("Rooted alternating-cycle types", len(rows), flush=True)
    return keys, rows


def exclusions(m, cap, cycles):
    keys, rows = cycles
    # For a far side the marking bound in coefficient() already prices j-l.
    weights = [up(cap[l]*(cap[j-l] if e else 1)*cap[r-l]*cap[T-j-r+l])
               for e, j, r, l in keys]
    base = singleton_terms(m, cap, 0)
    slope = singleton_terms(m, cap, 1)-base
    ticket = [up(base+k*slope)*GRID for k in range(11)]
    worst = [0, 0]
    for root, k, vector in rows:
        worst[root] = max(worst[root], ticket[k]+dot(weights, vector))
    triples = (W-m)//2 if worst[1] >= worst[0] else max(0, W-2*m)
    squares = W-m+triples
    total = F((W-squares)*worst[0]+squares*worst[1], W*GRID**2)
    return total + 2*comb(T, 8)*marked(T, 8)


def verify(work, src):
    global cm
    sys.path[:0] = [str(src), str(src.parent/"two-triple-cuts")]
    import marked_components as cm

    tab = tables(work, src)
    masses, first = charts()
    cycles = cycle_table()
    margins = []
    for m in range(301, W+1):
        if m not in tab[N]:
            raise ValueError(f"missing m={m}")
        regions = {i: envelope(tab, m, i) for i in range(1, T+1)}
        cap = {i: region[0] for i, region in regions.items()}
        cap[0] = F(1)
        p = F(tab[N][m], UNIT)
        d = charge(m, regions, masses, first)
        b = exclusions(m, cap, cycles)
        gap = (2*p-d-b)*GRID//1
        if gap <= GRID//100:
            raise ArithmeticError((m, gap, up(p), up(d), up(b)))
        margins.append((gap, m, up(p), up(d), up(b)))
        if m % 100 == 0:
            print("Through", m, "minimum", min(margins), flush=True)
    print("Verified", len(margins), "counts. Minimum (gap, m, P, D, exclusions)", min(margins))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path, help="local Git clone of NOELOO6/wild-number")
    repo = parser.parse_args().repo.resolve()
    with TemporaryDirectory() as folder:
        work = Path(folder)
        data = subprocess.check_output(["git", "-C", repo, "archive", REVISION, "cases"])
        subprocess.run(["tar", "-xf", "-", "-C", work], input=data, check=True)
        verify(work, work/"cases/absorption")


if __name__ == "__main__":
    main()

