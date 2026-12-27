"""Checks for Theorem 1 (standard library only).

1. H_7 is connected and vertex-transitive with 14 vertices and 70 edges.
2. The number of matchings of K_14, counted by enumeration, exceeds 2^21.
3. Every multiset of paths and even cycles with 2m vertices in total embeds in the prism (m = 3..9).
4. For random pairs of matchings on 14 of 16 vertices, G1 & G2 contains the copy of H_7 given by the embedding.
"""
import itertools
import random


def prism(m):
    V = [(i, a) for i in range(m) for a in (0, 1)]
    E = {frozenset(((i, 0), (i, 1))) for i in range(m)}
    E |= {frozenset(((i, a), ((i + 1) % m, a))) for i in range(m) for a in (0, 1)}
    return V, E


def count_matchings(k):
    def rec(free):
        if len(free) < 2:
            return 1
        rest = free[1:]
        return rec(rest) + sum(rec(rest[:j] + rest[j + 1:]) for j in range(len(rest)))
    return rec(tuple(range(k)))


def place(components):
    """components: list of (vertex sequence, is_cycle). Returns the map sigma of Lemma 3."""
    sigma, c, odd = {}, 0, []
    for seq, cyc in components:
        if len(seq) % 2:
            assert not cyc
            odd.append(seq)
            continue
        half = len(seq) // 2
        spots = [(c + i, 0) for i in range(half)] + [(c + i, 1) for i in reversed(range(half))]
        sigma.update(zip(seq, spots))
        c += half
    assert len(odd) % 2 == 0
    for p, q in zip(odd[::2], odd[1::2]):
        i, j = len(p) // 2, len(q) // 2
        first = [(c + k, 0) for k in range(i, -1, -1)] + [(c + k, 1) for k in range(i)]
        second = [(c + i + k, 1) for k in range(j + 1)] + [(c + i + k, 0) for k in range(j, 0, -1)]
        sigma.update(zip(p, first))
        sigma.update(zip(q, second))
        c += i + j + 1
    return sigma, c


def components(V, M1, M2):
    adj = {v: set() for v in V}
    for e in M1 | M2:
        x, y = e
        adj[x].add(y)
        adj[y].add(x)
    seen, out = set(), []
    for v in sorted(V, key=lambda v: len(adj[v])):  # path ends first, then cycles
        if v in seen:
            continue
        seq = [v]
        seen.add(v)
        while True:
            nxt = [w for w in adj[seq[-1]] if w not in seen]
            if not nxt:
                break
            seq.append(nxt[0])
            seen.add(nxt[0])
        out.append((seq, len(seq) > 2 and seq[0] in adj[seq[-1]]))
    return out


def partitions(n, top):
    if n == 0:
        yield []
    for k in range(min(n, top), 0, -1):
        for r in partitions(n - k, k):
            yield [k] + r


V, E = prism(7)
nonE = {frozenset(p) for p in itertools.combinations(V, 2)} - E
assert len(V) == 14 and len(E) == 21 and len(nonE) == 70
for s, b in itertools.product(range(7), (0, 1)):
    f = {(i, a): ((i + s) % 7, a ^ b) for i, a in V}
    assert {frozenset(f[x] for x in e) for e in nonE} == nonE
assert {((0 + s) % 7, 0 ^ b) for s in range(7) for b in (0, 1)} == set(V)
reach, stack = {V[0]}, [V[0]]
while stack:
    x = stack.pop()
    for y in V:
        if y not in reach and frozenset((x, y)) in nonE:
            reach.add(y)
            stack.append(y)
assert reach == set(V)
print("H_7: 14 vertices, 70 edges, connected, vertex-transitive")

small = [count_matchings(k) for k in range(11)]
I = [1, 1]
for k in range(2, 21):
    I.append(I[-1] + (k - 1) * I[-2])
assert small == I[:11]
assert I[14] == 2390480 > 2 ** 21 and I[12] < 2 ** 18
print("matchings: enumeration agrees with the recurrence up to 10; I(14) =", I[14], "> 2^21 =", 2 ** 21)

total = 0
for m in range(3, 10):
    PV, PE = prism(m)
    for parts in partitions(2 * m, 2 * m):
        big = [p for p in parts if p % 2 == 0 and p >= 4]
        rest = [p for p in parts if not (p % 2 == 0 and p >= 4)]
        for flags in set(tuple(sorted(zip(big, fl))) for fl in itertools.product((False, True), repeat=len(big))):
            comps, t = [], 0
            for size, cyc in list(flags) + [(p, False) for p in rest]:
                comps.append((list(range(t, t + size)), cyc))
                t += size
            sigma, used = place(comps)
            assert used == m and sorted(sigma.values()) == sorted(PV)
            for seq, cyc in comps:
                for x, y in zip(seq, seq[1:] + seq[:1] if cyc else seq[1:]):
                    assert frozenset((sigma[x], sigma[y])) in PE
            total += 1
print("Lemma 3: all", total, "component types with 6 to 18 vertices embed")

rng = random.Random(1)
n = 16
pairs = [frozenset(p) for p in itertools.combinations(range(n), 2)]
for _ in range(3000):
    S = rng.sample(range(n), 14)
    graphs, matchings = [], []
    for _ in range(2):
        perm = rng.sample(S, 14)
        size = rng.randint(0, 7)
        M = {frozenset(perm[2 * i:2 * i + 2]) for i in range(size)}
        matchings.append(M)
        graphs.append({p for p in pairs if (p <= set(S) and p not in M) or (not p <= set(S) and rng.random() < 0.5)})
    sigma, used = place(components(S, *matchings))
    assert used == 7 and sorted(sigma.values()) == sorted(V)
    inv = {b: a for a, b in sigma.items()}
    common = graphs[0] & graphs[1]
    assert all(frozenset(inv[x] for x in e) in common for e in nonE)
print("3000 random pairs in the family on 16 vertices: the intersection contains the predicted copy of H_7")
