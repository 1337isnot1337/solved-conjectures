"""Finite construction and coefficient checks for NEXT.md, with no optimality inference."""

from itertools import combinations, product
from math import comb, log
from pathlib import Path
from runpy import run_path

turan = run_path(str(Path(__file__).with_name("check_examples.py")))["turan"]


def construction(r, k, m, endpoint=False):
    """Use all ordinary words or a budgeted allocation at alpha=k/r and n=r*d^m."""
    d, q, p = r - 1, r - 2, r - 3
    labels, active = set(range(1, r + 1)), set(range(1, k + 1))
    pivot = {i: i - 1 for i in active}
    parts = {a: [] for a in labels}

    def add(a):
        v = k + sum(map(len, parts.values()))
        parts[a].append(v)
        return v

    mark = {(a, s): add(a) for a in labels for s in range(m)}
    aux = {}
    for i in active - {2}:
        w = 3 if i in (1, 3) else min(labels - {1, 2, 3, i})
        aux[i] = {a: add(a) for a in labels - {1, 2, w}}
    between = [(v, u) for x, y in combinations(aux.values(), 2)
               for a, v in x.items() for b, u in y.items() if a != b]
    cost = len(between) + p * ((k - 1) * q * m - (k - 3))
    D = sum((-1)**j * comb(k - 3, j) * (p - j)**m for j in range(k - 2))
    J = comb(k - 1, 2) * m * p**(m - 1)
    copies2 = (p + (k - 3) * (p + 1)) * D
    K = (1 + p) * p**m + copies2
    gain = k * d * m - r * d * comb(m, 2) + k * q**m + J + K + k - 3 - cost
    counts = {a: d**m for a in active}
    if endpoint:
        n = r * d**m
        budget = int(k * n * log(n, d) / r)
        assert d**(r * budget) <= n**(k * n) < d**(r * (budget + 1))
        target, slack = divmod(budget - turan(n, r) + turan(n - k, r) + gain, m - 1)
        counts = {a: (target - (k - 1) * p + a - 1) // k for a in active}
        counts[1] -= J
        counts[2] -= copies2
        counts[3] -= p**(m + 1)

    users, original, families = {}, {}, {}

    def user(a, omissions, contacts, skip=None):
        v = add(a)
        users[v] = (a, omissions, contacts, skip)
        return v

    for a in active:
        required, free = [], []
        for word in product(sorted(labels - {a}), repeat=m):
            sources = {i for i in active if (2 if i == 1 else 1) == a and i not in word}
            if a == 3 and min(word) >= 4:
                sources.add(2)
            needed = sources or any(word.count(i) >= m - 1 for i in word)
            (required if needed else free).append((word, sources | {a}))
        assert len(required) <= counts[a] <= len(required) + len(free)
        for word, contacts in (required + free)[:counts[a]]:
            base = tuple((i,) for i in word)
            v = user(a, base, contacts)
            original[a, word] = v
            if a == 3 and 2 in contacts:
                i = 1
            elif a == 2 and 1 in contacts and len(active - {1, 2} - set(word)) == 1:
                i, = active - {1, 2} - set(word)
            else:
                continue
            clones = {y: user(a, base, contacts | {i}, y) for y in aux[i].values()}
            other = user(a, base, {2, i}) if i >= 4 else None
            families[v] = (i, clones, other)
    for i, j in combinations(active - {1}, 2):
        for s in range(m):
            for tail in product(labels - {1, i, j}, repeat=m - 1):
                word = [(b,) for b in tail]
                word.insert(s, (i, j))
                user(1, word, {1, i, j})
    assert len(users) == len(original) + J + K - p**m
    h = len(users) + p * (k - 1)
    if endpoint:
        assert h == target
    else:
        n = k + r * (max(map(len, parts.values())) + 2)
    for a in labels:
        remaining = (n - k + a - 1) // r - len(parts[a])
        assert remaining >= 2
        for _ in range(remaining):
            add(a)

    mask = {a: sum(1 << v for v in parts[a]) for a in labels}
    adj = [0] * n
    for a in labels:
        neighbors = (1 << n) - (1 << k) - mask[a]
        for v in parts[a]:
            adj[v] = neighbors

    def join(v, w):
        adj[v] |= 1 << w
        adj[w] |= 1 << v

    def omit(v, w):
        assert adj[v] >> w & 1 and adj[w] >> v & 1
        adj[v] ^= 1 << w
        adj[w] ^= 1 << v

    for i in active - {1, 2, 3}:
        join(pivot[1], pivot[i])
    for (a, s), v in mark.items():
        for i in active - {a}:
            join(pivot[i], v)
        for b in labels - {a}:
            for t in range(s):
                omit(v, mark[b, t])
    for v, w in between:
        omit(v, w)
    for i, clique in aux.items():
        for a, v in clique.items():
            join(v, pivot[i])
            if i >= 4:
                join(v, pivot[1])
            for (b, s), w in mark.items():
                if a != b:
                    omit(v, w)
    for v, (a, word, contacts, skip) in users.items():
        for i in contacts:
            join(v, pivot[i])
        for s, row in enumerate(word):
            for b in row:
                omit(v, mark[b, s])
        if skip is not None:
            omit(v, skip)

    edges = sum(z.bit_count() for z in adj) // 2
    assert edges == turan(n - k, r) + gain - (m - 1) * h
    if endpoint:
        assert turan(n, r) - edges == budget - slack

    def transversal(pool, needed):
        """Search all cliques meeting every required part."""
        if not needed:
            return True
        a = min(needed, key=lambda b: (pool & mask[b]).bit_count())
        choices = pool & mask[a]
        while choices:
            v = choices.bit_length() - 1
            choices ^= 1 << v
            if transversal(pool & adj[v], needed - {a}):
                return True
        return False

    for v in pivot.values():
        assert not transversal(adj[v], labels)
    for v, w in combinations(pivot.values(), 2):
        if adj[v] >> w & 1:
            assert not (adj[v] & adj[w]) & ((1 << k) - 1)
            for a in labels:
                assert not transversal(adj[v] & adj[w], labels - {a})

    witnesses = 0

    def block(v, w, clique):
        nonlocal witnesses
        assert not adj[v] >> w & 1 and len(set(clique)) == d
        bits = sum(1 << x for x in clique)
        assert adj[v] & adj[w] & bits == bits
        assert all(adj[x] & bits == bits ^ (1 << x) for x in clique)
        witnesses += 1

    for v, (a, word, _, _) in users.items():
        for s, row in enumerate(word):
            for b in row:
                if len(row) == 1:
                    clique = [pivot[a]] + [mark[c, s] for c in labels - {a, b}]
                else:
                    j, = set(row) - {b}
                    clique = [pivot[j], original[j, (1,) * m]]
                    clique.extend(mark[c, s] for c in labels - {1, b, j})
                block(v, mark[b, s], clique)
    for v, (i, clones, other) in families.items():
        if i in (1, 3):
            f, g = (2, 3) if i == 1 else (1, 2)
            base = {pivot[i], original[i, (f,) * m], original[f, (g,) * m]}
        else:
            base = {pivot[1], pivot[i], original[1, (2,) * m]}
        clique = base | set(aux[i].values())
        for y, x in clones.items():
            block(x, y, clique - {y})
        if other is not None:
            block(v, pivot[i], clique - {pivot[i]})
            block(other, pivot[1], clique - {pivot[1]})
    assert len({adj[v] for v in users}) == len(users)
    return n, witnesses


def coefficient(r):
    """Enumerate the relaxed constraints of Sections 4–6 for every k at rank r."""
    p = r - 3

    def scores(available, edges):
        # Masks 1, 2, 4 stand for pivots 1, 2, j. Distinct pairs must
        # disagree on two adjacent pivots. A triple may have up to p copies.
        pairs = [x for x in (3, 5, 6) if x & available == x]
        for size in range(len(pairs) + 1):
            for subset in combinations(pairs, size):
                if all(x ^ y in edges for x, y in combinations(subset, 2)):
                    yield size, False
                    if available == 7:
                        for count in range(1, p + 1):
                            yield size + count, True
                        if size == 0:
                            yield 2, True

    best = {}
    for a, b in product((0, 1), repeat=2):
        # At j, a and b indicate the choices g1=j and g2=j.
        values = []
        for to_two, e1, e2 in product((0, 1), repeat=3):
            edges = {5 * e1, 6 * e2} - {0}
            groups = scores(4 + a + 2 * b, edges), scores(3 + 4 * to_two, edges)
            for (u, triple_j), (v, triple_two) in product(*groups):
                if triple_j and (e1 or (e2 and triple_two)):
                    continue
                # Reserve one primary unit. Allow one fallback unit when gj != 2.
                values.append(u + v - 1 + (1 - to_two))
        best[a, b] = max(values)
    for k in range(3, r + 1):
        maximum = max(
            int(x == y > k) + sum(best[x == i, y == i] for i in range(3, k + 1))
            for x, y in product(range(3, r + 1), repeat=2)
        )
        assert maximum == (k - 1) * p + k - 2
    return r - 2


if __name__ == "__main__":
    samples = [construction(r, k, m) for r in range(5, 9)
               for k in range(3, r + 1) for m in (2, 3)]
    samples.extend(construction(5, k, m, True) for k, m in [(3, 5), (4, 6)])
    print("Graphs", len(samples), "largest order", max(n for n, _ in samples),
          "permanent omissions", sum(count for _, count in samples))
    print("Coefficient comparisons", sum(coefficient(r) for r in range(5, 31)))
