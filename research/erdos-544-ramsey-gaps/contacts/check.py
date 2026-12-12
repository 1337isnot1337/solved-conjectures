"""Finite checks for the path projection and the use of fresh witnesses."""

from itertools import combinations, product

A, B, D = 1, 2, 4
images = {0: set(), A: {0, 6}, B: {1, 3}, A | B: {1, 3, 6}, D: {5, 7}}
labels = {0: A, 1: B, 3: B, 5: D, 6: A, 7: D}
edges = {(0, 1), (0, 7), (1, 5), (3, 7), (5, 6), (6, 7)}


def independent(vertices):
    return not any(u in vertices and v in vertices for u, v in edges)


def projection(chosen):
    if not chosen or chosen == (0,):
        return 0
    if len(chosen) <= 2:
        return labels[chosen[-1]]
    assert len(chosen) == 3
    return A | B


def check_local():
    for triple in combinations(labels, 3):
        assert not all(pair in edges for pair in combinations(triple, 2))
    for s, t in product(images, repeat=2):
        assert independent(images[s])
        assert s & t or images[s].isdisjoint(images[t])
    by_size = [0] * 7
    states = []
    for size in range(7):
        for chosen in combinations(labels, size):
            if not independent(chosen):
                continue
            by_size[size] += 1
            old = projection(chosen)
            assert old in images and size - old.bit_count() in (0, 1)
            for s in images:
                if images[s].isdisjoint(chosen):
                    assert not old & s
                    if chosen == (0,):
                        assert not s & A or s & B
            states.append((chosen, old))
    print("Independent subsets by size:", by_size)
    return states


def contacts(pair, mask):
    return (pair[0] if mask & 1 else 0) | (pair[1] if mask & 2 else 0)


def check_three(states):
    # Two independent outside vertices, numbered 0 and 1, in that order.
    # For each of three paths use all choices of their two contacts.
    pairs = list(product(images, repeat=2))
    old_max = {}
    lift = {}
    for pair in pairs:
        for outside in range(4):
            allowed = [s for s in images if not s & contacts(pair, outside)]
            old_max[pair, outside] = [
                s for s in allowed if not any(s != t and s | t == t for t in allowed)
            ]
            blocked = set().union(*(images[pair[i]] for i in range(2) if outside >> i & 1))
            for target in images:
                lift[pair, outside, target] = max(
                    len(chosen) for chosen, old in states
                    if not old & ~target and blocked.isdisjoint(chosen)
                )

    tested = large = reused = 0
    for paths in product(pairs, repeat=3):
        alpha = max(
            out.bit_count() + sum(max(t.bit_count() for t in old_max[pair, out])
                                  for pair in paths)
            for out in range(4)
        )
        for out in range(4):
            for trace in product(*(old_max[pair, out] for pair in paths)):
                # Even a locally maximal trace suffices for this check.
                deficit = alpha - out.bit_count() - sum(t.bit_count() for t in trace)
                used = marks = 0
                for pair, t in zip(paths, trace):
                    if t:
                        marks += 1
                        continue
                    candidates = [i for i in range(2) if out >> i & 1 and pair[i] & A]
                    assert candidates
                    fresh = [i for i in candidates if not used >> i & 1]
                    if not fresh:
                        reused += 1
                        marks += 1
                    else:
                        witness = fresh[0]
                        used |= 1 << witness
                        marks += int(bool(pair[witness] & B))
                for kept in range(4):
                    if kept & ~out:
                        continue
                    tested += 1
                    size = kept.bit_count() + sum(
                        lift[pair, kept, t] for pair, t in zip(paths, trace)
                    )
                    if size >= alpha + 2:
                        large += 1
                        assert marks >= deficit + 2
    assert large and reused
    print("Contact assignments:", len(pairs) ** 3)
    print("Trace and retained-set checks:", tested)
    print("Cases reaching alpha + 2:", large)
    print("Steps with all witnesses used:", reused)


if __name__ == "__main__":
    check_three(check_local())
