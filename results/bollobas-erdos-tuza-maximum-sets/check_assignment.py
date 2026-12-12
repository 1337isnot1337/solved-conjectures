"""Finite tests of the ingredients of assignment.md and amplification.md."""
from itertools import combinations, permutations, product
from math import comb, isqrt


def ceildiv(x, y):
    return -(-x // y)


def side(B, L):
    return isqrt(4 * B * L - 1) + 1 + 2 * L


def array_tests():
    records = attacks = 0
    for B in range(1, 60):
        for L in range(1, 10):
            S = side(B, L)
            assert S * (S // L) >= B
            cells = set()
            for a in range(B):
                j, part = divmod(a, S // L)
                rc = [(r, (r + j) % S) for r in range(part * L, (part + 1) * L)]
                assert len({r for r, _ in rc}) == len({c for _, c in rc}) == L
                assert all(0 <= r < S and 0 <= c < S for r, c in rc)
                assert cells.isdisjoint(rc)
                cells.update(rc)
                records += 1
                if B > 6 or L > 4:
                    continue
                # One row, one column, and the three (column, bit) labels.
                required = [{("r", r), ("c", c), *((i, c, a >> i & 1) for i in range(3))}
                            for r, c in rc]
                all_labels = set.union(*required)
                for pins in combinations(all_labels, L - 1):
                    assert any(block.isdisjoint(pins) for block in required)
                    attacks += 1
    return records, attacks


def collision_tests():
    # Compare all occupancies with the union bound for specified repeats.
    patterns = estimates = 0
    for G in range(2, 6):
        for K in range(1, 7):
            counts = [0] * (K + 1)
            for f in product(range(G), repeat=K):
                repeat = K - len(set(f))
                counts[repeat] += 1
                patterns += 1
            for u in range(1, K + 1):
                assert sum(counts[u:]) * G**u <= G**K * comb(K, u) * K**u
                estimates += 1
    return patterns, estimates


def stages():
    # Three buckets, two ranks. Set aside one repeated object at most.
    # Check the count of unresolved objects as well as the assigned ranks.
    trials = 0
    masks = ((0,), (1,), (0, 1))
    for z in product(range(3), repeat=3):
        if len(set(z)) < 2:
            continue
        for ranks in product(masks, repeat=3):
            for bad in (None, *product(range(3), range(2))):
                send = {}
                pending = set()
                kept = set()
                for i, pair in enumerate(ranks):
                    if z[i] in kept:
                        pending.update((i, r) for r in pair)
                        continue
                    kept.add(z[i])
                    for r in pair:
                        group = (z[i], r)
                        if group == bad:
                            pending.add((i, r))
                        else:
                            assert group not in send
                            send[group] = i, r
                assigned = set(send.values())
                assert not assigned & pending
                assert len({i for i, _ in pending}) <= 3 - len(kept) + int(bad is not None)
                assert assigned | pending == {(i, r) for i, pair in enumerate(ranks) for r in pair}
                assert all(len({i for (u, _), (i, _) in send.items() if u == j}) <= 1
                           for j in range(3))
                trials += 1
    return trials


def blocks():
    # The ordered-pair graph in Alon's Theorem 1.3 at k = 3.
    points = range(6)
    edges = list(permutations(points, 2))
    cuts = []
    for source in combinations(points, 3):
        mask = {i for i, (s, t) in enumerate(edges) if s in source and t not in source}
        assert len(mask) == 9
        assert all(edges[i][1] != edges[j][0] for i, j in permutations(mask, 2))
        cuts.append(mask)
    assert max(i * (6 - i) for i in range(7)) == 9
    attacks = 0
    for lost in combinations(range(30), 3):
        assert any(c.isdisjoint(lost) for c in cuts)
        attacks += 1
    cycle = {edges.index((i, (i + 1) % 4)) for i in range(4)}
    assert all(not c.isdisjoint(cycle) for c in cuts)
    # A non-target has nonzero difference polynomial in each of two stages.
    # Every possible linear difference over the field is tried, with repeats
    # of one block at all ranks in a bucket giving the very same mark set.
    sets = set()
    for u, v in product(range(31), repeat=2):
        if not u and not v:
            continue
        s = frozenset(i for i in range(30) if (u + (i + 1) * v) % 31 == 0)
        assert len(s) <= 1
        sets.add(s)
    for a, b in product(sets, repeat=2):
        assert any(c.isdisjoint(a | b) for c in cuts)
    return attacks, len(sets)**2


def sizes():
    inputs = layers = 0
    for k in (9, 10, 11, 12, 13, 14, 15):
        Q = 1 << k
        for l in (31, 36, 42, 49, 72, 120, 161, 229):
            N = Q**l
            if 4 * N > 1 << Q:
                continue
            H = N // Q**24
            d = l + 1
            assert Q**(d - 1) < 2 * N + 1 <= Q**d
            assert Q**30 <= N and H > 0
            assert d <= Q
            # The maximum allowed m gives an upper bound for the slot counts.
            K = H
            address_count = sender_estimate = nstep = 0
            while K:
                G = K * Q**3
                L = ceildiv(H * Q**3, K)
                assert 4 * 5 * H * Q <= 3 * K * L
                B = ceildiv(4 * N * Q**2, G)
                S = side(B, L)
                assert S * (S // L) >= B
                assert B <= 5 * N // (K * Q)
                assert S * K <= 12 * isqrt(N * H) * Q
                address_count += Q * G * 4 * L
                sender_estimate += Q * G * (Q**5 * S + Q**7 * L)
                K //= Q
                layers += 1
                nstep += 1
            assert nstep <= d
            M = 1 << (address_count - 1).bit_length()
            assert M <= 16 * H * Q**8
            assert M.bit_length() - 1 <= Q
            assert sender_estimate <= 12 * isqrt(N * H) * Q**11 + 2 * H * Q**15
            assert M * Q**9 <= 16 * N // Q**7
            inputs += 1
    return inputs, layers


if __name__ == "__main__":
    assert __debug__
    print("Records and label attacks", *array_tests())
    print("Maps and repeat bounds", *collision_tests())
    print("Partial block requests", stages())
    print("Inner graph deletions and two-stage mark patterns", *blocks())
    print("Integer parameter cases and layers", *sizes())
