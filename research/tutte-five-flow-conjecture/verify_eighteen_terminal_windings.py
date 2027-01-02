"""Compare all residual-unit pairings with exact physical current assignments."""

from collections import Counter
from itertools import combinations_with_replacement, permutations, product


def pairings(minority, majority):
    for first, second in permutations(majority, 2):
        yield ((minority[0], first), (minority[1], second),
               tuple(i for i in majority if i not in (first, second)))


def check_local_pairings():
    found = set()
    for groups in pairings((0, 1), range(2, 9)):
        groups = [sum(1 << j for j in group) for group in groups]
        for selections in product((0, 1), repeat=3):
            found.add(sum(group * take for group, take in zip(groups, selections)))
    expected = {bits for bits in range(512)
                if ((bits >> 2).bit_count() - (bits & 3).bit_count()) % 5 == 0}
    assert found == expected
    return len(found)


def add(x, y):
    return tuple((a + b) % 5 for a, b in zip(x, y))


def check_signatures(signatures, start=(0, 0, 0)):
    nonzero = tuple(s for s in signatures if any(s))
    zero = (0, 0, 0)
    assert all((sum(s[i] for s in signatures) + 2*start[i]) % 5 == 0 for i in range(3))
    types = {s.index(0) for s in nonzero if 0 in s}
    axes = (any(all(s[i] == 0 for s in nonzero) for i in range(3))
            or (len(nonzero) == 3 and len(types) == 3))
    good_sizes = []
    for bits in range(1 << len(signatures)):
        total = start
        for i, signature in enumerate(signatures):
            if bits & (1 << i):
                total = add(total, signature)
        if all(total):
            good_sizes.append(bits.bit_count())
    if start == zero:
        assert bool(good_sizes) != axes
    if good_sizes:
        assert min(good_sizes) <= 3
        assert len(good_sizes)*8 >= 1 << len(signatures)
        return 'repairs'
    if any(all(s[i] == 0 for s in nonzero) for i in range(3)):
        return 'fixed'
    assert len(nonzero) <= 3
    return 'triangle' if start == zero else 'affine plane'


def check_abstract_patterns():
    singular = [(i, j, (-i-j) % 5) for i, j in product(range(5), repeat=2)
                if (i or j) and (i == 0 or j == 0 or (i+j) % 5 == 0)]
    count = 0
    # Close the last signature by the zero-total condition without requiring
    # that last signature itself to be singular.
    for size in range(6):
        for initial in combinations_with_replacement(singular, size):
            closing = tuple(-sum(s[i] for s in initial) % 5 for i in range(3))
            check_signatures(initial + (closing,))
            count += 1
    b, c = (0, 1, 4), (4, 0, 1)
    translations = [(0, 0, 0), b, c, add(b, c)]
    plane = [(i, j, (-i-j) % 5) for i, j in product(range(5), repeat=2)]
    trapped = {w for w in plane if all(0 in add(w, t) for t in translations)}
    assert trapped == {(0, 0, 0), (1, 4, 0)}
    return count


def check_signed_patterns():
    representatives = []
    for i, j in product(range(5), repeat=2):
        w = (i, j, (-i-j) % 5)
        if w < tuple(-a % 5 for a in w):
            representatives.append(w)
    count = 0
    for size in range(6):
        for columns in combinations_with_replacement(representatives, size):
            start = tuple(-3*sum(s[i] for s in columns) % 5 for i in range(3))
            check_signatures(columns, start)
            count += 1
    return count


def check_deleted_k33(private):
    # Cubic centers 0 and 1 survive. Sites 2, 3, 4 are the neighbors of the
    # deleted third center. List each edge once with its positive current.
    physical = [(0, 2, 1), (2, 1, 1), (0, 3, 1),
                (3, 1, 1), (1, 4, 2), (4, 0, 2)]
    if private:
        physical[1] = (1, 2, 2)
        physical[4] = (4, 1, 1)
    boundary = [0, 0, 0]
    for u, v, value in physical:
        if u >= 2:
            boundary[u-2] += value
        if v >= 2:
            boundary[v-2] -= value
    start = tuple(x % 5 for x in boundary)
    assert start == ((2, 0, 3) if private else (0, 0, 0))
    arcs = []
    for e, (u, v, value) in enumerate(physical):
        arcs.extend([(u, v, e, 1)]*(4-value))
        arcs.extend([(v, u, e, -1)]*(value-1))
    choices = []
    for site in (0, 1):
        incoming = [i for i, arc in enumerate(arcs) if arc[1] == site]
        outgoing = [i for i, arc in enumerate(arcs) if arc[0] == site]
        minority, majority = sorted((incoming, outgoing), key=len)
        assert len(minority) == 2 and len(majority) == 7
        choices.append(list(pairings(minority, majority)))

    initial = [a for _, _, a in physical]
    seen_currents = set()
    counts = Counter()
    for left, right in product(*choices):
        signatures = []
        changes = []
        # Each residual unit has exactly one ordinary endpoint in this graph,
        # so its component is exactly one paired passage or one five-unit hub.
        for group in left + right:
            boundary = [0, 0, 0]
            delta = [0]*len(physical)
            for i in group:
                u, v, edge, direction = arcs[i]
                delta[edge] += direction
                if u >= 2:
                    boundary[u-2] += 1
                else:
                    boundary[v-2] -= 1
            changes.append(delta)
            signatures.append(tuple(x % 5 for x in boundary))
        counts[check_signatures(signatures, start)] += 1
        states = {tuple(initial)}
        for change in changes:
            states |= {tuple(a+b for a, b in zip(row, change)) for row in states}
        seen_currents.update(states)

    actual = set()
    for row in product(range(1, 5), repeat=len(physical)):
        imbalance = [0]*5
        for (u, v, _), current in zip(physical, row):
            imbalance[u] += current
            imbalance[v] -= current
        if all(imbalance[v] % 5 == 0 for v in (0, 1)):
            actual.add(row)
    assert seen_currents == actual
    assert sum(counts.values()) == 42**2
    return len(actual), counts


if __name__ == '__main__':
    print(f'{check_local_pairings()} feasible local capacity-unit patterns.')
    print(f'{check_abstract_patterns():,} zero-sum signature lists.')
    print(f'{check_signed_patterns():,} signed signature lists with arbitrary boundary.')
    for private in (False, True):
        assignments, partition_types = check_deleted_k33(private)
        name = 'private' if private else 'zero boundary'
        print(f'{name}: {assignments} physical assignments recovered from '
              f'{sum(partition_types.values()):,} pairings: {dict(partition_types)}.')
