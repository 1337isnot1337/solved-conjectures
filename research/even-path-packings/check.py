"""Optional checks for PROOF.md. Standard library only, about ten seconds.

1. Theorem 1: in small graphs G_{k,m} every path of length 2k has exactly one end in {h_0, h_r}.
2. Proposition 4: for k = 2, 3, 4 no pair (J, S) satisfies (P0), (P1) and (P2). For k = 5 some pairs do.
"""
from collections import Counter
from itertools import combinations


def add(adj, a, b):
    adj.setdefault(a, set()).add(b)
    adj.setdefault(b, set()).add(a)


def walk(adj, start, top, visit):
    seen = {start}

    def go(x, length):
        visit(x, length)
        if length < top:
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    go(y, length + 1)
                    seen.discard(y)

    go(start, 0)


def theorem1(gaps, m):
    adj = {}
    for i, g in enumerate(gaps):
        for j in range(m):
            p = [("h", i)] + [("v", i, j, t) for t in range(1, g)] + [("h", i + 1)]
            for a, b in zip(p, p[1:]):
                add(adj, a, b)
    last, top, count = {("h", 0), ("h", len(gaps))}, sum(gaps) + 1, Counter()
    for s in adj:
        walk(adj, s, top, lambda x, n: n == top and count.update([len({s, x} & last)]))
    return top, {ends: c // 2 for ends, c in count.items()}


def hub_sets(last, chosen, top):
    yield tuple(chosen)
    for x in range(last + 2, top + 1):
        yield from hub_sets(x, chosen + [x], top)


def patterns(k):
    top, found = 2 * k - 1, []
    for hubs in hub_sets(0, [0], top):
        adj = {}
        for j in range(3):
            node = [(p, 0) if p in hubs else (p, j) for p in range(top + 1)]
            for a, b in zip(node, node[1:]):
                add(adj, a, b)
        ends = {n: set() for n in (2 * k - 2, 2 * k - 1, 2 * k)}
        for p in range(top + 1):
            walk(adj, (p, 0), 2 * k, lambda x, n: n in ends and ends[n].add((p, x[0])))
        forced = set(hubs) | {top}
        free = [p for p in range(top + 1) if p not in forced]
        for r in range(len(free) + 1):
            for extra in combinations(free, r):
                s = forced | set(extra)
                p0 = all(a in s or b in s for a, b in ends[2 * k])
                p1 = all((a in s) == (b in s) for a, b in ends[2 * k - 1])
                p2 = not any(a in s and b in s for a, b in ends[2 * k - 2])
                if p0 and p1 and p2:
                    found.append((hubs, tuple(sorted(s))))
    return found


def require(ok, text):
    if not ok:
        raise SystemExit("FAILED: " + text)
    print("ok:", text)


if __name__ == "__main__":
    for gaps, m, want in [((2, 2, 3, 2, 2), 3, 972), ((2, 2, 2, 3, 2, 2), 3, 2916)]:
        top, count = theorem1(gaps, m)
        require(count == {1: want}, f"blocks {gaps}, m={m}: all {want} paths of length {top} have exactly one end in the end hubs")
    top, count = theorem1((2, 2, 3), 3)
    require(count.get(0, 0) > 0, "blocks (2, 2, 3): the claim fails, so the check can detect a failure")
    for k in (2, 3, 4):
        require(not patterns(k), f"k={k}: no pattern (J, S)")
    require(((0, 3, 5, 7, 9), (0, 2, 3, 5, 7, 9)) in patterns(5), "k=5: the pattern in the remarks satisfies the rules")
