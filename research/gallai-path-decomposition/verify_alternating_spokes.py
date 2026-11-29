"""Reproduce the alternating-spoke shortage and finite-lift checks."""

from collections import Counter
from itertools import product
from random import Random


def assign(edges, types):
    """Independent optimizer: fix the E phases, then run two matchings."""
    even = [x for x, k in enumerate(types) if k == "E"]
    best = -1, {}, ()
    for bits in product(range(2), repeat=len(even)):
        phase = dict(zip(even, bits))
        owner = []
        for side in range(2):
            slots = {}
            def augment(i, seen):
                for x in edges[i]:
                    capacity = (types[x] == "O") + 2*(phase.get(x) == side)
                    for j in range(capacity):
                        slot = x, j
                        if slot in seen:
                            continue
                        seen.add(slot)
                        if slot not in slots or augment(slots[slot], seen):
                            slots[slot] = i
                            return True
                return False
            for i in range(len(edges)):
                augment(i, set())
            owner.append({i: x for (x, _), i in slots.items()})
        covered = sum(map(len, owner))
        if covered > best[0]:
            best = covered, phase, owner
        if covered == 2*len(edges):
            break
    return 2*len(edges)-best[0], best[1], best[2]


def shortage(word, cyclic):
    u = [i for i, x in enumerate(word) if x == "U"]
    if not u:
        return word.count("E") % 2 if cyclic else 0
    if cyclic:
        return 2*len(u)
    return 2*(len(u)-1) + ("E" in word[:u[0]]) + ("E" in word[u[-1]+1:])


def edges_of(p):
    return [frozenset((a, b)) for a, b in zip(p, p[1:])]


def lift(paths, neighbors, extra):
    edges = [(p[0], p[-1]) for p in paths]
    types = ["U" if not ns else "O" if len(ns) % 2 else "E" for ns in neighbors]
    missed, phase, owners = assign(edges, types)
    k = 1 + max(map(len, neighbors))//2 + extra
    owned_paths = {}
    for side, pairs in enumerate(owners):
        for i, x in pairs.items():
            p = paths[i]
            owned_paths.setdefault((x, side), []).append(p if p[0] == x else p[::-1])

    output = []
    for x, ns in enumerate(neighbors):
        if not ns:
            continue
        marks = [(0, m) for m in ns]
        shift = [0, 0]
        assembled = [[] for _ in range(k)]
        for j in range(len(marks)+1):
            side = (j + phase.get(x, 0)) % 2
            if j in (0, len(marks)):
                options = owned_paths.setdefault((x, side), [])
                p = options.pop() if options else [x]
            else:
                p = [x]
            for i in range(k):
                copy = side*k + (i+shift[side]) % k + 1
                part = [(copy, v) for v in p]
                if j == 0:
                    part = part[::-1] + marks[:1]
                elif j == len(marks):
                    part = marks[-1:] + part
                else:
                    part = [marks[j-1], *part, marks[j]]
                assembled[i].extend(part if j == 0 else part[1:])
            shift[side] += 1
        output.extend(assembled)
    assert all(not lst for lst in owned_paths.values())
    for side in range(2):
        for i, p in enumerate(paths):
            if i not in owners[side]:
                output.extend([(side*k + j + 1, x) for x in p] for j in range(k))

    expected = Counter()
    for copy in range(1, 2*k+1):
        for p in paths:
            expected.update(edges_of([(copy, v) for v in p]))
        for x, ns in enumerate(neighbors):
            expected.update(frozenset(((copy, x), (0, m))) for m in ns)
    assert all(len(p) >= 2 and len(p) == len(set(p)) for p in output)
    assert Counter(e for p in output for e in edges_of(p)) == expected
    assert len(output) == k*(sum(bool(ns) for ns in neighbors)+missed)
    return len(output), missed <= types.count("U")


def main():
    words = 0
    for n in range(1, 8):
        for w in product("UOE", repeat=n):
            for cyclic in range(1+(n > 1)):
                edges = [(i, (i+1) % n) for i in range(n-1+cyclic)]
                assert assign(edges, w)[0] == shortage(w, cyclic), (w, cyclic)
                words += 1

    rng = Random(583)
    count = good = 0
    for _ in range(600):
        n, s = rng.randint(2, 9), rng.randint(2, 9)
        neighbors = [rng.sample(range(s), rng.randrange(s+1)) for _ in range(n)]
        paths = []
        used = set()
        degrees = Counter()
        for _ in range(15):
            p = rng.sample(range(n), rng.randint(2, min(n, 4)))
            edges = set(edges_of(p))
            if degrees[p[0]] < 2 and degrees[p[-1]] < 2 and not edges & used:
                paths.append(p)
                used.update(edges)
                degrees.update((p[0], p[-1]))
        a, b = lift(paths, neighbors, rng.randrange(4))
        count += a
        good += b
    print(f"{words:,} exact shortage comparisons; 600 lifts, {count:,} paths, "
          f"{good} within the Gallai lift budget")


if __name__ == "__main__":
    main()
