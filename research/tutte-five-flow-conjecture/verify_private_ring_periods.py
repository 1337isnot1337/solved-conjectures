"""Check the two punctures, period transfers and seam extensions of one torus cell."""

from collections import Counter, deque
from itertools import combinations, product

from verify_private_torus_periods import torus_rows


# An A_0 to B_5 path signed in the x, y, z coordinates.
PATH = {0: 1, 8: 1, 17: -1, 20: -1, 27: -1}


def ports(row):
    return (row[0], row[12], -row[22] % 5), (row[7], row[16], -row[27] % 5)


def distance(adj, source, target, omitted=None):
    queue = deque([(source, 0)])
    seen = {source}
    while queue:
        u, length = queue.popleft()
        if u == target:
            return length
        for v in adj[u]:
            if v not in seen and {u, v} != omitted:
                seen.add(v)
                queue.append((v, length + 1))
    return None


def check_topology():
    edges = ([(i, 11 + (i - 2) % 11) for i in range(11)]
             + [((i - 1) % 11, 11 + i) for i in range(11)]
             + [(i, 11 + i) for i in range(11)])
    adj = [set() for _ in range(22)]
    divergence = [0] * 22
    for i, (u, v) in enumerate(edges):
        current = PATH.get(i, 0) * (1 if i < 22 else -1)
        divergence[u] += current
        divergence[v] -= current
        if {u, v}.isdisjoint({0, 16}):
            adj[u].add(v)
            adj[v].add(u)
    assert divergence == [int(v == 0) - int(v == 16) for v in range(22)]
    native = [(u, v) for u, v in edges if v in adj[u]]
    sites = set(range(22)) - {0, 16}
    assert len(native) == 27 and all(distance(adj, 1, v) is not None for v in sites)
    assert {distance(adj, u, v, {u, v}) for u, v in native} == {5}
    sockets = [20, 12, 11, 7, 4, 5]
    assert min(distance(adj, a, b) for a, b in combinations(sockets, 2)) == 3


def transfer(total, delta, flux, allow_private=False):
    shifts = [flux * PATH.get(i, 0) for i in range(33)]
    full = set()
    one_zero = [set(), set()]

    def extend(x, zeros):
        i = len(x)
        if i == 11:
            y, z = torus_rows(x, delta)
            row = [(value + change) % 5 for value, change in zip(x + y + z, shifts)]
            left, right = ports(row)
            assert sum(left) % 5 == sum(right) % 5 == flux
            lost = row.count(0)
            if lost == 0:
                full.add((left, right))
            elif lost == 1 and allow_private:
                for j, word in enumerate((left, right)):
                    if 0 in word:
                        one_zero[j].add(word)
            return
        choices = range(5) if i < 10 else [(total - sum(x)) % 5]
        for value in choices:
            lost = zeros + ((value + shifts[i]) % 5 == 0)
            if i >= 1:
                lost += (x[-1] + value + delta + shifts[11+i-1]) % 5 == 0
            if i >= 2:
                lost += (x[-2] + x[-1] + value + delta + shifts[22+i-2]) % 5 == 0
            if lost <= int(allow_private):
                extend(x + [value], lost)

    extend([], 0)
    return full, one_zero


def check_transfers(flux):
    words = [w for w in product(range(1, 5), repeat=3) if sum(w) % 5 == flux]
    floors = []
    for total, delta in product(range(5), repeat=2):
        probe = (total, delta, flux) == (1, 0, 0)
        pairs, private = transfer(total, delta, flux, probe)
        if probe:
            expected = {w for w in product(range(5), repeat=3)
                        if sum(w) % 5 == 0 and w.count(0) == 1}
            assert len(pairs) == 135 and len(expected) == 12
            assert private == [expected, expected]
        if (total, delta, flux) == (0, 0, 0):
            assert not pairs
            continue
        left = Counter(u for u, _ in pairs)
        right = Counter(v for _, v in pairs)
        floors.append(min(min(left[w], right[w]) for w in words))
    assert min(floors) == (10 if flux == 0 else 11)
    print(f"Flux {flux}, {len(floors)} period classes, minimum degree {min(floors)} of {len(words)}")


if __name__ == "__main__":
    check_topology()
    check_transfers(0)
    check_transfers(1)
