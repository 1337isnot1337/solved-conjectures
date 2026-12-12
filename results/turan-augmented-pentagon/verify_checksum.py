"""Finite checks for the augmented-cycle construction. Standard library only.

From this directory run python3 verify_checksum.py without -O. The estimates
for arbitrary n and r are proved on paper. The code is a diagnostic.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial as fac, prod
from random import Random


def capacities(r):
    return [16 * r // (2**i * fac(i)) for i in range(r + 1)] + [0]


def bands(bounds):
    """Entry t has centre offset[t] and radius radius[t], 1 <= t <= r."""
    offsets, radii = [0], [0]
    modulus = 0
    for t in range(1, len(bounds) - 1):
        radius = 2 * fac(t) * bounds[t-1] + fac(t+1) * bounds[t+1]
        offsets.append(modulus + radius)
        radii.append(radius)
        modulus += 2 * radius + 1
    return modulus, offsets, radii


def load_sum(load, alternating=True):
    """Count ordered pairs directly, without using the difference formula."""
    answer = 0
    for t in range(1, max(load) + 1):
        count = sum(u >= t-1 and v >= t for i, u in enumerate(load)
                    for v in load[i+1:])
        answer += (-1 if alternating and t % 2 else 1) * fac(t) * count
    return answer


def check_increments():
    # Additional stress cases allow tall bins for small r. These use the
    # corresponding wider bands and make no claim about their total length.
    q = 5
    checked, pairs = 0, 0
    modulus, offsets, radii = bands([q] * 8 + [0])
    for load in product(range(7), repeat=q):
        old = load_sum(load)
        changes = []
        for i, k in enumerate(load):
            t = k + 1
            new = load[:i] + (t,) + load[i+1:]
            delta = load_sum(new) - old
            left = sum(h >= t-1 for h in load[:i])
            right = sum(h >= t+1 for h in load[i+1:])
            assert delta == (-1)**t * (fac(t)*left - fac(t+1)*right)
            assert abs(delta) + fac(t)-1 <= radii[t]
            centre = offsets[t] + delta
            assert fac(t)-1 <= centre <= modulus-fac(t)
            changes.append((t, centre))
            checked += 1
        for (t, x), (s, y) in combinations(changes, 2):
            # With a common old digit string, same-height insertions
            # have a common tail. Their two low parts differ by < t!.
            if t == s:
                assert (-1)**t * (y - x) >= fac(t)
            else:
                assert abs(x-y) > (fac(t)-1) + (fac(s)-1)
            pairs += 1

    # Omitting the alternating signs makes the bins indistinguishable.
    a, b = (1, 2, 0), (0, 2, 1)
    assert load_sum(a, False) == load_sum(b, False)
    assert load_sum(a) != load_sum(b)
    return checked, pairs


def partitions(total, cap):
    """Positive bin loads in nonincreasing order."""
    if total == 0:
        yield ()
    for size in range(min(total, cap), 0, -1):
        for tail in partitions(total-size, size):
            yield (size,) + tail


def valid(loads, bounds):
    return all(sum(k >= j for k in loads) <= bounds[j]
               for j in range(1, max(loads) + 1))


def check_average():
    for r in range(2, 257):
        modulus, _, _ = bands(capacities(r))
        assert 0 < modulus <= 273*r
    profiles = 0
    for r in range(2, 19):
        q = 4*r
        bounds = capacities(r)
        modulus, _, _ = bands(bounds)
        all_maps, under_caps, successes = 0, 0, Fraction(0)
        for loads in partitions(r, r):
            profiles += 1
            multiplicities = Counter(loads).values()
            ways = (fac(q)//fac(q-len(loads))
                    // prod(fac(k) for k in multiplicities))
            ways *= fac(r)//prod(fac(h) for h in loads)
            all_maps += ways
            if valid(loads, bounds):
                under_caps += ways
                successes += ways * prod(1 - Fraction(1, 2**(p+1))
                                         for p in range(1, max(loads)))
        assert all_maps == q**r
        assert 4 * under_caps >= 3 * all_maps
        assert 2 * successes >= under_caps
        assert successes / (all_maps * modulus) >= Fraction(1, 728*r)
    return profiles


def check_graph(pairs):
    # Direct two-colouring without using the ordered-gap proof.
    adj = defaultdict(set)
    for x, y in pairs:
        adj[x].add(y)
        adj[y].add(x)
    colour = {}
    for root in adj:
        if root in colour:
            continue
        colour[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v in adj[u]:
                if v in colour:
                    assert colour[v] != colour[u]
                else:
                    colour[v] = 1 - colour[u]
                    stack.append(v)


def experiment(r, bins, seed):
    """Build all residue classes, including every link in every class."""
    rng = Random(seed)
    n, q = len(bins), 4*r
    assert max(bins) < q
    bounds = capacities(r)
    modulus, offsets, _ = bands(bounds)
    # Sample p+1 independent fair bits on each transversal, lazily.
    table = {}
    faces, inside = {}, {}
    links = defaultdict(list)
    counts = Counter()
    good = accepted = coupled = 0
    for edge in combinations(range(n), r):
        groups = [[] for _ in range(q)]
        for u in edge:
            groups[bins[u]].append(u)
        load = tuple(map(len, groups))
        if not valid(load, bounds):
            continue
        good += 1
        code = 0
        for p in range(1, max(load)):
            active = tuple(i for i in range(q) if load[i] > p)
            bits = 0
            for transversal in product(*(groups[i][p-1:p+1] for i in active)):
                key = (p, active, transversal)
                if key not in table:
                    table[key] = rng.getrandbits(p+1)
                bits ^= table[key]
            if not bits:
                break
            digit = (bits & -bits).bit_length() - 1
            assert 0 <= digit <= p
            code += fac(p) * digit
        else:
            accepted += 1
            coupled += sum(h >= 2 for h in load) >= 2
            base = load_sum(load)
            base += sum(sum(offsets[:k+1]) for k in load)
            residue = (base + code) % modulus
            counts[residue] += 1
            for u in edge:
                face = (residue, tuple(x for x in edge if x != u))
                assert faces.setdefault(face, bins[u]) == bins[u]
            for u, v in combinations(edge, 2):
                key = (residue, tuple(x for x in edge if x != u and x != v))
                links[key].append((u, v))
                if bins[u] == bins[v]:
                    assert inside.setdefault((key, bins[u]), code) == code
    for pairs in links.values():
        check_graph(pairs)
    assert sum(counts.values()) == accepted
    return (comb(n, r), good, accepted, coupled, len(links),
            sum(len(pairs) > 1 for pairs in links.values()))


def check_instances():
    cases = []
    for r in range(2, 9):
        n = r+6
        for b in (2, 3, 5, 8):
            cases.append((r, [i % b for i in range(n)]))
    # Include a fourth level under the actual caps (B4 = 1 at r = 24).
    cases.append((24, [0]*5 + [1]*3 + list(range(2, 20))))
    totals = [0]*6
    for i, (r, bins) in enumerate(cases):
        amounts = experiment(r, bins, 271828+i)
        totals = [x+y for x, y in zip(totals, amounts)]
    assert totals[0] > totals[1] > totals[2] > totals[3] > 0
    assert totals[4] > totals[5] > 0
    return len(cases), totals


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so all assertions execute.")
    print("increment identities and pairs of bins:", *check_increments())
    print("occupancy profiles:", check_average())
    instances, data = check_instances()
    print("instances:", instances)
    print("sets, within caps, passed, passed with coupled tests:", *data[:4])
    print("nonempty links, links with multiple edges:", *data[4:])
