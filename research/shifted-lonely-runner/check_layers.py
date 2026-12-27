"""Exact certificate for the shifted runner layer construction. Python 3.10+.

The only external inputs are fourteen SHA-256 pinned text tables by David H.
Silver. Use --data with the absolute path of his repro/shifted_88 directory
for offline replay. Without it we fetch just the pinned public tables.
"""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from math import prod
from pathlib import Path
from urllib.request import urlopen

SOURCE = "https://raw.githubusercontent.com/silverdavi/lonely-runner/45499b244b281e753f162a4f0f89c1e3dabaf585/repro/shifted_88/"
DIGEST = {
    "patterns": "3592659e09e1b7b0b98cc649031a27f18132d4b0f756a03e93f04b3ba6d5519a",
    "new": "0110777baa566d4208fcbcedd07f4da332c81174750418a1624a07d237300f5a",
    "newer": "8911c2f29d7684b6296e8bfa11476faaa2d214ec25252a01fc6d51af72e1bf41",
    "rounds": "32763608a7c11a4eaf37a93becbb19905a622364b99ae6a466db0acba79cd76c",
    "layers": "ad94786f7de18c2e8d6fcb0a0d637af8c970c5406f4907a92583f57ffc319f69",
    "packs": "bc74598c500069fb5664e69bd5f282d2f5136d281b8201cf8bea3a245f48173b",
    "repack": "54e063e4eb3a02f94ee1b6902713c332055c64bdaafb3c6050b7411019e69aef",
    "stage": "5ae9ea48aa8283ac19dc9f6a429467d847191ebe3d992ca74fbbb23ffbf43a26",
    "bonus": "46927e6ca7af953e83325e986b9db2e86b1f672231e74941b67d7f8adf5b02d1",
    "boost": "9841d12fdcaba518eedcb2afdb157751c7a70a08ccf69682fba90065585bf680",
    "sharing": "df3bce01f8a1c6342f8001c5ebf88b2684882bc9410a35a2647780b1c3823fe0",
    "rational": "0442ffa01894198b48092495806211998c523504baa4be2e7353b5cd4004fc5d",
    "late": "ce38e9ea26bcdd7030487f4550f7de4501415a80bf85a0a2831e9f1280600fa1",
    "rules": "6afb0ab213be6f7292d02f4361a121d6f9cc1240cff16428f65e5031f7488cc8",
}
CAP = 100_000_000_000
TIERS = ((23, 25_000_000), (53, 2_500_000), (151, 1_000_000))
BASE = Q(8, 35)


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def controls():
    check(not covered(4, {8: (0, -4)}), "half interval passed")
    check(not covered(4, {1: (3, 0)}), "missing residue passed")
    patch = {8: None, 12: (2, 2), 16: (0, -4), 24: (2, 2), 48: None}
    check(all(covered(v, patch) for v in (8, 16, 24, 48)), "patch")
    check(not covered(48, {12: (2, 2)}), "erased witness passed")
    check(not list(extensions(6, {12: None, 16: (0, 0)})), "collision")
    # The high-weight option blocks two others on [3, 5), giving 2 there
    # and 1 in both tails. A disjoint fourth option adds 1 on [4, 6).
    sample = [(1, 4, (1, 2), 1), (3, 5, (2, 3), 2), (4, 8, (3, 4), 1),
              (4, 6, (5,), 1)]
    check(allocate(sample, 8) == [(1, 1), (3, 1), (4, 1), (5, -1),
                                  (6, -1), (8, -1)], "calendar conflicts")
    check(allocate([(1, 3, (1,), 1), (3, 5, (1,), 1)], 5) ==
          [(1, 1), (5, -1)], "abutting intervals")
    check(integrate([(3, 1), (7, -1)], [1, 2, 3], 9) ==
          Q(1, 3) - Q(1, 7) + Q(1, 6) - Q(1, 9), "tier boundary")


def table(root, *names):
    for key in names:
        path = ("shifted/" if key == "rules" else "baseline/shifted/") + key + ".txt"
        if root is None:
            url = SOURCE + path
            with urlopen(url, timeout=10) as response:
                check(response.geturl() == url, "redirect")
                data = response.read(65537)
        else:
            data = (root / path).read_bytes()
        check(sha256(data).hexdigest() == DIGEST[key], path)
        for line in data.decode("utf-8").splitlines():
            if line.strip() and not line.lstrip().startswith("#"):
                yield [part.strip() for part in line.split("|")]


def covered(q, rule):
    for k in (1, 3):
        spans = []
        for v, phase in rule.items():
            if phase is None or 4 * v % q:
                continue
            a, b = phase
            m = 4 * v // q
            if (m * k + a) % 4 == 0:
                spans.append((Q(-4 - b, m), Q(4 - b, m)))
        end = -1
        for left, right in sorted(spans):
            if left > end:
                break
            end = max(end, right)
        if end < 1:
            return False
    return True


def label(v):
    for p in (2, 3, 5, 7):
        while v % p == 0:
            v //= p
    return v


def gain(rule):
    return sum((phase is None) - v % 2 for v, phase in rule.items())


def parse(lines):
    for i, (header, deleted, *groups) in enumerate(lines):
        fields = header.split()
        if len(fields) > 1:
            check(int(fields[0]) == i, header)
        t, *parts = map(int, fields[-1].split(":"))
        rule = {}
        for group in [deleted, *groups]:
            pair, sep, speeds = group.rpartition(":")
            phase = None
            if sep:
                a, b = pair.split(",")
                phase = int(a), Q(b)
            for v in map(int, speeds.split(",")):
                check(v > 0 and v not in rule, header)
                check(phase is not None or v % 2 == 0, "odd deletion")
                rule[v] = phase
        for q in rule:
            if q % 2 == 0:
                check(q % 4 == 0 and q <= 2*t and covered(q, rule), (i, q))
        g = gain(rule)
        check(t > 0 and g > 0 and (not parts or g == parts[0]), header)
        yield t, g, parts[1] if len(parts) == 2 else None, rule


def ordinary(root):
    simple = list(parse(table(root, "patterns", "new", "newer", "rounds")))
    check(len(simple) == 109, "primitive count")
    yield from simple
    for head, parts in table(root, "layers", "packs", "repack", "stage"):
        t, g, *spans = map(int, head.split())
        rule = {}
        for part in parts.split():
            factor, i = map(int, part.split(":"))
            t0, _, _, src = simple[i]
            check(factor > 0 and factor % 2 and factor*t0 <= t, head)
            for v, phase in src.items():
                w = factor * v
                if w in rule:
                    check(phase == rule[w] == (0, 0), "invalid overlap")
                rule[w] = phase
        check(gain(rule) == g, head)
        yield t, g, spans[0] if spans else 1, rule


def extensions(t, rule):
    used = set(rule)
    steps = []
    for q, phase in rule.items():
        if phase is not None or q % 12:
            continue
        while 2*q <= CAP:
            u = 2*q // 3
            fresh = {u, 2*u, 2*q, 4*q}
            if not used.isdisjoint(fresh):
                break
            used.update(fresh)
            steps.append((max(t, 2*q), q))
            q *= 4
    yield from sorted(steps)


def jumps(moves, top):
    # For each span, only its best affordable gain matters.
    starts = defaultdict(list)
    for (t, s), g in moves.items():
        starts[t].append((7**s, g))
    cuts = set()
    for t in starts:
        while t <= top:
            cuts.add(t)
            t *= 7
    active, out = {}, []
    for x in sorted(cuts):
        for d, g in starts.get(x, ()):
            active[d] = max(active.get(d, 0), g)
        best = max(g + bisect_right(out, x // d) for d, g in active.items())
        check(best >= len(out), "nonmonotone")
        out += [x] * (best - len(out))
    return out


def layers(root):
    old, new = {}, {}
    count = 0
    example = False
    for t, g, s, rule in ordinary(root):
        count += 1
        check(s > 0 and all(label(v) == 1 and v % 7**s for v in rule), "span")
        old[t, s] = max(old.get((t, s), 0), g)
        new[t, s] = max(new.get((t, s), 0), g)
        for k, (x, q) in enumerate(extensions(t, rule), 1):
            if (count, t, g, s, k, x, q) == (197, 150000, 65, 2, 1, 155520, 77760):
                example = True
            new[x, s] = max(new.get((x, s), 0), g + k)
    check(count == 351 and example, "menu and worked example")
    a, b = jumps(old, CAP), jumps(new, CAP)
    check(bisect_right(a, 51_018_336) == 341, "old jumps")
    check(a[:84] == b[:84] and a[84:86] == [158760, 172032], "reference")
    check(b[84:86] == [155520, 158760], "first improvements")
    check(len(b) >= len(a) and all(x <= y for x, y in zip(b, a)), "dominance")
    delta = BASE * (sum(Q(1,x) for x in b) - sum(Q(1,x) for x in a)
                    - Q(len(b)-len(a), CAP))
    check(delta > Q(1224, 10**9), "density increment")
    print("ordinary", len(a), len(b), "increment x 10^15", int(delta * 10**15), flush=True)
    return b


def windows(root, steps):
    records, primes = [], set()
    helper_rows = list(parse(table(root, "bonus", "boost", "sharing",
                                   "rational", "late", "rules")))
    check(len(helper_rows) == 68, "helper count")
    for t, g, _, rule in helper_rows:
        H = tuple(sorted({label(v) for v in rule}))
        for h in H:
            d, p = h, 2
            while d > 1:
                if d % p == 0:
                    primes.add(p)
                    d //= p
                else:
                    p += 1
        check(len(steps) >= g and t >= 624, "helper range")
        cuts = sorted({t} | {x*h for x in steps[:g] for h in H if x*h > t})
        def profit(y):
            return g - sum(bisect_right(steps, y // h) for h in H)
        check(profit(cuts[-1]) <= 0, "unbounded window")
        for lo, hi in zip(cuts, cuts[1:]):
            w = profit(lo)
            if w > 0:
                check(hi <= 4320 * min(H), "auxiliary budget")
                records.append((lo, hi, H, w))
    check((len(primes), len(records)) == (28, 71), "helper count")
    return records, sorted(primes)


def smooth(primes, limit):
    values = [1]
    for p in primes:
        for v in values.copy():
            while v*p <= limit:
                v *= p
                values.append(v)
    return sorted(values)


def allocate(placements, boundary):
    # Each entry is a half-open interval, a label tuple and an extra saving.
    # Count active competitors, including self. Partition each lifetime into
    # pieces on which its priority stays constant.
    by_label = defaultdict(list)
    for j, (lo, hi, H, w) in enumerate(placements):
        check(0 < lo < hi <= boundary and w > 0 and H and len(set(H)) == len(H),
              "invalid placement")
        for v in H:
            by_label[v].append(j)
    groups = defaultdict(list)
    for j, (lo, hi, H, w) in enumerate(placements):
        competitors = set()
        for v in H:
            competitors.update(by_label[v])
        changes = defaultdict(int)
        for k in competitors:
            a, b, _, _ = placements[k]
            if a < hi and lo < b:
                changes[max(lo, a)] += 1
                changes[min(hi, b)] -= 1
        start, count = lo, 0
        for end, d in sorted(changes.items()):
            if d:
                if start < end:
                    groups[-w, count].append((H, j, start, end))
                count += d
                start = end
        check(start == hi and count == 0, "conflict endpoints")
    del by_label

    # Processing a whole piece is equivalent to applying the priority order
    # separately at each budget. Each reserved label carries its own calendar.
    calendars = defaultdict(list)
    jumps_here = defaultdict(int)
    for key in sorted(groups):
        for H, j, lo, hi in sorted(groups.pop(key)):
            a, b, labels, w = placements[j]
            check(a <= lo < hi <= b and labels == H and w == -key[0], "provenance")
            blocked = sorted((l, r) for v in H for l, r in calendars[v]
                             if l < hi and lo < r)
            left = lo
            for l, r in blocked + [(hi, hi)]:
                if left < l:
                    for v in H:
                        calendars[v].append((left, l))
                    jumps_here[left] += w
                    jumps_here[l] -= w
                left = max(left, r)
                if left >= hi:
                    break
    for cal in calendars.values():
        end = 0
        for a, b in sorted(cal):
            check(end <= a < b, "double booking")
            end = b
    return [(x, d) for x, d in sorted(jumps_here.items()) if d]


def sweep(primes, limit, records):
    boundary = 624 * (limit + 1)
    scales = smooth(primes, limit)

    def supported(h):
        for p in primes:
            while h % p == 0:
                h //= p
        return h == 1

    placements = []
    for a, b, H, w in records:
        if not all(supported(h) for h in H):
            continue
        for m in scales:
            if a*m >= boundary:
                break
            labels = tuple(h*m for h in H)
            placements.append((a*m, min(b*m, boundary), labels, w))
    print("start tier", max(primes), "windows", len(placements), flush=True)
    return allocate(placements, boundary)


def integrate(previous, scales, boundary):
    # Sum over r of the integral of D(X/r) dX/X^2 up to the new boundary.
    # Traversing r downwards admits each jump only once.
    i = value = 0
    prefix, result = Q(), Q()
    for r in reversed(scales):
        while i < len(previous) and previous[i][0]*r < boundary:
            x, d = previous[i]
            value += d
            prefix += Q(d, x)
            i += 1
        result += prefix/r - Q(value, boundary)
    return result


def main(root):
    controls()
    steps = layers(root)
    records, primes = windows(root, steps)
    print("verified windows", len(records), flush=True)
    density = BASE * sum(Q(1, x) for x in steps)
    old_primes, previous, cap = set(), [], None
    for last, limit in TIERS:
        block = {p for p in primes if p <= last}
        check(old_primes < block and (cap is None or limit <= cap), "tier order")
        jumps_here = sweep(block, limit, records)
        weight = BASE * prod(Q(p-1, p) for p in block)
        gross = sum(Q(d, x) for x, d in jumps_here)
        overlap = integrate(previous, smooth(block-old_primes, limit), 624*(limit+1))
        check(gross >= overlap, "nesting")
        density += weight * (gross - overlap)
        print("tier", last, limit, "jumps", len(jumps_here),
              "seed x 10^15", int(density * 10**15), flush=True)
        old_primes, previous, cap = block, jumps_here, limit
    check(0 < density < 1, "range")
    reciprocal = 1/density - 1
    print("reciprocal x 10^12 floor", int(reciprocal * 10**12))
    print("density SHA-256", sha256(str(density).encode("ascii")).hexdigest())
    check(reciprocal < Q("87.94423"), "target")
    print("PASS")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("--data", type=Path)
    args = cli.parse_args()
    if args.data is not None:
        check(args.data.is_absolute(), "supply an absolute data directory")
    main(args.data)
