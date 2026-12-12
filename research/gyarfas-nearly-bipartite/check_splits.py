"""Check the disk routings and exhaust the colored circuits in splits.md.

Standard library only. Assertions are part of the verifier.
"""

from functools import cache
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

ABC = "abcdefghijklm"
SITES = tuple(product(range(11), (3, 5, 7, 9)))
# Interior matching, branch ports and gate numbers, required bits, six paths.
TESTS = (
    ("ai bd fh", "bdhi", "5275", "0101", "bd bgai bh di djekfh hci"),
    ("ai bd fh", "adfi", "4592", "0101", "af agbd ai di djekf fhci"),
    ("aj be cd fi gh", "cegj", "5735", "0000", "cdj chg cifke ebg ej gaj"),
    ("ai be cd fh", "acef", "9572", "0010", "af agbe aic cdje chf ekf"),
    ("ai bd fh", "adfi", "4532", "0101", "af agbd ai di djekf fhci"),
    ("aj be cd fi gh", "dehj", "8662", "0000", "dch difke dj ebh ej hgaj"),
)


def cross(a, b):
    i, j = sorted(a)
    u, v = b
    return (i < u < j) != (i < v < j)


def network(sites):
    """Return the medial matching and the ordered copies of the eleven ports."""
    groups, ends, cuts = [], {}, {}
    count = 0
    for i in range(11):
        ks = sorted((k for j, k in sites if j == i), reverse=True)
        groups.append(range(count, count + len(ks) + 1))
        ends[(2*i - 1) % 22] = 2*count
        for k in ks:
            forward = (2*i + k - 1) % 22
            cuts.setdefault(forward, []).append((k, 2*count + 1, 2*count + 2))
            count += 1
        ends[2*i] = 2*count + 1
        count += 1
    arcs = []
    for j in range(11):
        if j in cuts and j+11 in cuts:
            return None
        head = j if j in cuts else j+11
        prev = ends[(head + 11) % 22]
        for _, left, right in sorted(cuts.get(head, ()), reverse=True):
            arcs.append((prev, left))
            prev = right
        arcs.append((prev, ends[head]))
    assert sorted(sum(arcs, ())) == list(range(2*count))
    if sum(cross(x, y) for x, y in combinations(arcs, 2)) != 55:
        return None
    return arcs, groups


def prefix(arcs):
    """Xor of two entries gives the set of chords across that interval."""
    changes = [0] * (2 * len(arcs))
    for j, (a, b) in enumerate(arcs):
        changes[a] = changes[b] = 1 << j
    out = [0]
    for delta in changes:
        out.append(out[-1] ^ delta)
    return out


def linked(arcs, pairs):
    """Lam's interval inequalities for a partial matching, including singletons."""
    n = len(arcs)
    perm = list(range(n))
    for a, b in pairs:
        assert a != b and perm[a] == a and perm[b] == b
        perm[a], perm[b] = b, a
    target = [(2*i+1, 2*perm[i]) for i in range(n)]
    assert not any(cross(e, f) for e, f in combinations(target, 2))
    m, t = prefix(arcs), prefix(target)
    return all((m[i] ^ m[j]).bit_count() >= (t[i] ^ t[j]).bit_count()
               for j in range(1, 2*n+1) for i in range(j))


def paths(rim, disk, bits, routes):
    """rim gives cyclic order and the original port at each node."""
    edges = {frozenset((u, v)): int(a != b)
             for (u, a), (v, b) in zip(rim, rim[1:] + rim[:1])}
    for e in disk:
        assert frozenset(e) not in edges
        edges[frozenset(e)] = 0
    used, pairs = set(bits), set()
    for walk in routes.split():
        assert len(set(walk)) == len(walk) and used.isdisjoint(walk[1:-1])
        used.update(walk[1:-1])
        pairs.add(frozenset((walk[0], walk[-1])))
        parity = bits[walk[0]] ^ bits[walk[-1]]
        for a, b in zip(walk, walk[1:]):
            parity ^= edges[frozenset((a, b))]
        assert parity == 1
    assert len(bits) == 4 and len(routes.split()) == 6
    assert pairs == set(map(frozenset, combinations(bits, 2)))


def rim_order(groups):
    return [(ABC[j], i) for r in range(11) for i in [5*r % 11]
            for j in reversed(groups[i])]


def check_tests():
    counts = []
    for matching, branches, digits, bits, routes in TESTS:
        pairs = matching.split()
        ports = {ABC.index(a): int(h) for a, h in zip(branches, digits)}
        paths(rim_order([[i] for i in range(11)]), pairs,
              dict(zip(branches, map(int, bits))), routes)
        local = [s for s in SITES if s[0] in ports]
        count = 0
        for cuts in subsets(local):
            arcs, groups = network(cuts)
            def node(a):
                i = ABC.index(a)
                return groups[i][sum(k > ports[i] for j, k in cuts if j == i)]
            assert linked(arcs, [(node(a), node(b)) for a, b in pairs])
            count += 1
        counts.append(count)
    assert counts == [3200, 4224, 3744, 1888, 4224, 2560]
    print("Local four-port tests:", counts)


@cache
def compatible(a, b):
    return network([a, b]) is not None


def subsets(options, fixed=()):
    """List every subset extending fixed whose pairs pass the geometric tests."""
    yield fixed
    for j, a in enumerate(options):
        tail = [b for b in options[j+1:] if compatible(a, b)]
        yield from subsets(tail, fixed + (a,))


def words():
    # One bit of an integer for each assignment to the ten free initial colors.
    # Gate 10 has color 0 at port a. All other colors follow from the cuts.
    all_bits = (1 << 1024) - 1
    initial = [0] + [sum(1 << t for t in range(1024) if t & (1 << j))
                            for j in range(10)]
    tests = []
    for _, branches, digits, bits, _ in TESTS:
        for d, r in product((1, -1), range(11)):
            tests.append([((d*ABC.index(a)+r) % 11,
                           int(h) if d == 1 else 11-int(h), int(b))
                          for a, h, b in zip(branches, digits, bits)])
    checked = 0
    for anchor in [(0, 3), (0, 5)]:
        rest = [s for s in SITES if s != anchor and compatible(anchor, s)]
        for cuts in subsets(rest, (anchor,)):
            checked += 1
            offsets = [0] * 11
            for i, k in cuts:
                offsets[i] ^= 1 << k
            def color(i, h):
                return initial[i] ^ (all_bits if (offsets[i] >> (h+1)).bit_count() % 2 else 0)
            live = all_bits
            for i, k in cuts:
                # The original crossing of the two wires must be an odd edge.
                j = (i - 5*k) % 11
                live &= ~(color(j, 10) ^ color((j+5) % 11, 1))
            for test in tests:
                if not live:
                    break
                same, opposite = live, live
                for i, h, b in test:
                    c = color(i, h)
                    same &= c if b else ~c
                    opposite &= ~c if b else c
                live &= ~(same | opposite)
            while live:
                bit = live & -live
                live -= bit
                word = "".join(str(int(bool(bit & color(i, h)))) for i in range(11)
                               for h in (10, 8, 6, 4, 2) if h == 10 or (i, h+1) in cuts)
                yield tuple(sorted(cuts)), word
    assert checked == 200446
    print("Normalized cut sets checked (including overlaps):", checked)


# One pair-only witness and four witnesses using a single tripod.
# Each tuple lists cuts, word, fixed pairs, tripod leaves and the auxiliary node,
# then the six-path lists (center bit 0 first, 1 second).
CASES = (
    (((0, 3), (8, 9)), "0101111101000", "ae bc fh jm", "",
     ("ab ae agmj bcidj bhfle ekj",)),
    (((0, 3), (9, 7)), "0110011011100", "bd fh jl", "aeim",
     ("hbaz hci hfl idjl iz lkez", "ab agmflke az bdje bhciz ez")),
    (((0, 5),), "011101100110", "ac ef ij", "dhkl",
     ("abhz acid aglfk djek dz kz", "fej fkz flgabh hcij hz jdz")),
    (((0, 5),), "011100100110", "be gh kl", "afji",
     ("hbaz hcidj hgl jekl jz lfz", "ab aglf az bekf bhcidjz fz")),
    (((0, 5), (10, 7)), "0111001001110", "ak ce gh", "bfji",
     ("ab agmlfz akej bhcidj bz jz", "cekf chg cidjz flmg fz gabz")),
)
REFLECTED = (((0, 5), (9, 9)), "0111011001100")
LAST = (((0, 3),), "010111110000")


def check_cases(found):
    assert found == {REFLECTED, LAST} | {(s, w) for s, w, *_ in CASES}
    sites, word = REFLECTED
    _, groups = network(sites)
    new_sites = tuple(sorted(((9-i) % 11, 12-k) for i, k in sites))
    new_word = "".join(word[j] for i in range(11) for j in reversed(groups[(9-i) % 11]))
    assert (new_sites, new_word) == CASES[1][:2]
    for sites, word, fixed, tripod, lists in CASES:
        arcs, groups = network(sites)
        pairs = fixed.split()
        links = [""]
        if tripod:
            a, b, c, d = sorted(tripod)
            links = [a+c, b+d]
            # The outermost fixed paths cut off pairwise disjoint intervals
            # missing the four terminals of the two diagonals.
            boundary = ABC[:len(arcs)]
            covered = set()
            for x, y in pairs:
                i, j = sorted((boundary.index(x), boundary.index(y)))
                intervals = [boundary[i:j+1], boundary[j:] + boundary[:i+1]]
                cap, = (s for s in intervals if set(tripod).isdisjoint(s))
                assert covered.isdisjoint(cap)
                covered.update(cap)
        for arc in links:
            matching = pairs + ([arc] if arc else [])
            assert linked(arcs, [(ABC.index(x), ABC.index(y)) for x, y in matching])
        disk = pairs + [v+"z" for v in tripod[:3]]
        colors = dict(zip(ABC, map(int, word)))
        assert len(lists) == len(links)
        for b, walks in enumerate(lists):
            colors["z"] = b
            ends = {end for walk in walks.split() for end in (walk[0], walk[-1])}
            paths(rim_order(groups), disk, {u: colors[u] for u in ends}, walks)
    _, groups = network(LAST[0])
    w = LAST[1]
    odd = {(2*i-1) % 11 for i in range(11) if w[groups[i][0]] == w[groups[(i+5) % 11][-1]]}
    assert odd == {0, 2}
    print("Seven words. Six ruled out by paths. Last crossing indices:", sorted(odd))


if __name__ == "__main__":
    check_tests()
    check_cases(set(words()))
