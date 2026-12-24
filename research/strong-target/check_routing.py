"""Test strong target thresholds by direct legal moves. Standard Python 3.10+."""

from itertools import permutations, product
from functools import cache


def canonical(g):
    # Sort by degree, then minimize over all permutations within degree classes.
    groups = {}
    for v, row in enumerate(g):
        groups.setdefault(row.bit_count(), []).append(v)
    blocks = [permutations(groups[d]) for d in sorted(groups)]
    best = None
    for parts in product(*blocks):
        order = sum(parts, ())
        label = tuple(sum(1 << j for j, y in enumerate(order) if g[x] >> y & 1) for x in order)
        if best is None or label < best:
            best = label
    return best


def graphs(n):
    if n == 0:
        return {()}
    return {
        canonical([row | ((m >> i & 1) << (n - 1)) for i, row in enumerate(g)] + [m])
        for g in graphs(n - 1)
        for m in range(1 << (n - 1))
    }


def qualifies(g):
    n = len(g)
    delta = min(a.bit_count() for a in g)
    if not delta or delta == n - 1:
        return False
    for u, a in enumerate(g):
        far = [v for v in range(n) if v != u and not a >> v & 1]
        if any(not a & g[v] & g[w] for v in far for w in far):
            return False
    return True


def connectivity(g):
    n = len(g)
    k = n - 1
    for left in range(1, 1 << n):
        if n - left.bit_count() >= k:
            continue
        seen = left & -left
        todo = seen
        while todo:
            bit = todo & -todo
            todo ^= bit
            fresh = g[bit.bit_length() - 1] & left & ~seen
            seen |= fresh
            todo |= fresh
        if left != seen:
            k = n - left.bit_count()
    return k


def counts(n, k):
    if n == 1:
        yield (k,)
    else:
        for x in range(k + 1):
            for part in counts(n - 1, k - x):
                yield (x,) + part


def check(g, t):
    n = len(g)
    k = connectivity(g)
    bound = max(n + 2 * t - 2, 4 * t + n - k - 2)
    targets = list(counts(n, t))
    labels = {d: 1 << i for i, d in enumerate(targets)}
    masks = {
        s: sum(labels[d] for d in targets if sum(x > 0 for x in d) == s)
        for s in range(1, min(t, n) + 1)
    }
    adj = [tuple(v for v in range(n) if a >> v & 1) for a in g]

    @cache
    def reachable(c):
        # Bit i records whether target i can be satisfied. Discarding a pebble is
        # harmless because a solution on a subconfiguration also works on c.
        if sum(c) == t:
            return labels[c]
        out = 0
        for u, x in enumerate(c):
            if not x:
                continue
            child = list(c)
            child[u] -= 1
            out |= reachable(tuple(child))
            if x >= 2:
                child[u] -= 1
                for v in adj[u]:
                    child[v] += 1
                    out |= reachable(tuple(child))
                    child[v] -= 1
        return out

    tested = 0
    for s, mask in masks.items():
        limit = bound - s + 1
        for c in counts(n, limit):
            hit = reachable(c)
            assert hit & mask == mask, (g, t, s, c, mask & ~hit)
            tested += mask.bit_count()
    assert any(reachable(c) & masks[1] != masks[1] for c in counts(n, bound - 1))
    reachable.cache_clear()
    return tested


def check_cycle_example():
    """Compare the two demands in the worked example on the complement of C6."""
    g = tuple(sum(1 << ((i + d) % 6) for d in (2, 3, 4)) for i in range(6))
    assert qualifies(g) and connectivity(g) == 3

    def move(c, x, y):
        assert c[x] >= 2 and g[x] >> y & 1
        child = list(c)
        child[x] -= 2
        child[y] += 1
        return tuple(child)

    c = (0, 5, 0, 1, 1, 1)
    for x, y in [(1, 3), (3, 0), (1, 5), (5, 2)]:
        c = move(c, x, y)
    assert c == (1, 1, 1, 0, 1, 0)

    pending = [(0, 7, 1, 0, 0, 0)]
    seen = set(pending)
    while pending:
        c = pending.pop()
        for x, count in enumerate(c):
            if count < 2:
                continue
            for y in range(6):
                if g[x] >> y & 1:
                    child = move(c, x, y)
                    if child not in seen:
                        pending.append(child)
                        seen.add(child)
    assert len(seen) == 76 and max(c[0] for c in seen) == 1
    print("C6 complement: split demand met, one-root obstruction verified on 76 states.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    check_cycle_example()
    total = tested = extra = smaller = without_universal = 0
    for n, number in [(3, 4), (4, 11), (5, 34), (6, 156)]:
        family = graphs(n)
        assert len(family) == number
        selected = [g for g in family if qualifies(g)]
        for g in selected:
            total += 1
            smaller += connectivity(g) < min(row.bit_count() for row in g)
            without_universal += all(row.bit_count() < n - 1 for row in g)
            # In a complete multipartite graph nonadjacent vertices are twins.
            extra += any(a != b and not a >> v & 1 for a in g for v, b in enumerate(g))
            for t in range(1, 4):
                tested += check(g, t)
        print(n, "vertices,", len(selected), "qualifying graphs", flush=True)
    print(total, "graphs,", extra, "outside the complete multipartite class.")
    print(
        smaller,
        "have connectivity below minimum degree,",
        without_universal,
        "have no universal vertex.",
    )
    print(tested, "configuration and demand pairs at the proposed bounds.")
