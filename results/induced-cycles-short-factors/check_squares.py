"""Bounded independent checks of SQUARES.md. Python 3.10+, standard library."""
from collections import Counter


def matching_patterns(k):
    # Squares are numbered as they are first reached. Rotate a new square to
    # meet its first matching edge at port 0. Reflections are not factored out.
    def visit(used, seen, pairs):
        if len(pairs) == 2*k:
            assert seen == k
            yield pairs
            return
        free = ((1 << (4*seen)) - 1) ^ used
        if not free:
            return  # closed a proper component
        i = (free & -free).bit_length() - 1
        for j in range(i+1, 4*seen):
            if used >> j & 1 or (i//4 == j//4 and j-i != 2):
                continue
            yield from visit(used | (1 << i) | (1 << j), seen,
                             pairs + ((i, j),))
        if seen < k:
            j = 4*seen
            yield from visit(used | (1 << i) | (1 << j), seen+1,
                             pairs + ((i, j),))
    yield from visit(0, 1, ())


def predicted_tight(k, pairs):
    # Look for literal copies of B or B minus a matching edge by following
    # the doubled interfaces, independently of the cut decomposition.
    ports = [[[] for _ in range(k)] for _ in range(k)]
    for i, j in pairs:
        if i//4 == j//4:
            return False
        ports[i//4][j//4].append(i % 4)
        ports[j//4][i//4].append(j % 4)
    doubles = [set() for _ in range(k)]
    for i in range(k):
        for j, group in enumerate(ports[i]):
            if len(group) > 2:
                return False
            if len(group) == 2:
                if abs(group[0] - group[1]) != 2:
                    return False
                doubles[i].add(j)
    if k == 3:
        return all(len(d) == 2 for d in doubles)
    used = set()
    for i, d in enumerate(doubles):
        if len(d) != 2:
            continue
        j, h = sorted(d)
        if used & {i, j, h} or len(ports[j][h]) != 1:
            return False
        used.update((i, j, h))
    return len(used) == k


def squares(k):
    return [(4*i + j, 4*i + (j+1) % 4) for i in range(k) for j in range(4)]


def adjacency(n, edges):
    adj = [0] * n
    for i, j in edges:
        assert i != j and not (adj[i] >> j & 1)
        adj[i] |= 1 << j
        adj[j] |= 1 << i
    assert all(m.bit_count() == 3 for m in adj)
    return adj


def direct(adj, chosen_mask):
    chosen = chosen_mask
    while chosen:
        v = chosen & -chosen
        if (adj[v.bit_length()-1] & chosen_mask).bit_count() != 2:
            return False
        chosen ^= v
    return True


def optimum(n, edges):
    # A spanning tree gives an independent cycle-space computation on the
    # original cubic graph. Check induced degrees at the ends of every edge.
    adj = adjacency(n, edges)
    comp = [1 << i for i in range(n)]
    walk = [0] * n
    basis = []
    ends = []
    for bit, (i, j) in enumerate(edges):
        ends.append((1 << i) | (1 << j))
        diff = walk[i] ^ walk[j] ^ (1 << bit)
        if comp[i] == comp[j]:
            basis.append(diff)
            continue
        move = comp[i]
        union = group = move | comp[j]
        while group:
            t = group & -group
            comp[t.bit_length()-1] = union
            if t & move:
                walk[t.bit_length()-1] ^= diff
            group ^= t
    assert len(basis) == n//2+1
    best = mask = 0
    for step in range(1, 1 << len(basis)):
        mask ^= basis[(step & -step).bit_length()-1]
        if mask.bit_count() <= best:
            continue
        vset = 0
        rest = mask
        while rest:
            e = rest & -rest
            vset |= ends[e.bit_length()-1]
            rest ^= e
        assert vset.bit_count() == mask.bit_count()
        if direct(adj, vset):
            best = vset.bit_count()
    return best


def ring(k):
    return [(4*i+j, 4*((i+1) % k)+j+1)
            for i in range(k) for j in (0, 2)]


def join_copies(t):
    pairs = []
    for i in range(t):
        for a, b in ring(3):
            other = (i+1) % t if a == 0 else i
            pairs.append((12*i+a, 12*other+b))
    return pairs


def test(k, pairs):
    r = optimum(4*k, squares(k) + list(pairs))
    assert r >= 2*k and (r == 2*k) == predicted_tight(k, pairs), (k, pairs, r)
    return r


def main():
    for k in range(1, 5):
        counts = Counter(test(k, pairs) for pairs in matching_patterns(k))
        print(k, sum(counts.values()), sorted(counts.items()), flush=True)
    for k in range(3, 9):
        assert test(k, ring(k)) == 6*(k//2)
    for t in (1, 2, 3):
        assert test(3*t, join_copies(t)) == 6*t
    # Break two edges at the same or different interfaces in a central
    # triangle and join each to a separate peripheral triangle.
    for other in (1, 2):
        pairs = [(12*i+a, 12*i+b) for i in range(3) for a, b in ring(3)]
        for x, y in ((0, 6), (other, 12)):
            (a, b), (c, d) = pairs[x], pairs[y]
            pairs[x], pairs[y] = (a, d), (c, b)
        r = test(9, pairs)
        print("two interfaces" if other == 2 else "one interface", r)
    # A proposed strengthening fails even on this Hamiltonian graph.
    edges = [(i, (i+1) % 10) for i in range(10)] + [
        (4, 9), (5, 7), (0, 2), (6, 8), (3, 1)]
    adj = adjacency(10, edges)
    good = [x for x in range(1024) if direct(adj, x)]
    assert max(map(int.bit_count, good)) == optimum(10, edges) == 6
    assert max((x | y).bit_count() for x in good for y in good) < 10
    print("rings, cut examples and the two-cover obstruction checked")


if __name__ == "__main__":
    main()
