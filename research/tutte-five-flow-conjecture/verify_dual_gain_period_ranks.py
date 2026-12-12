"""Check physical period ranks on the eleven-site torus and the sharp six-clique block."""

from collections import Counter
from itertools import combinations, product


def components(adj):
    count = 0
    seen = set()
    for u in range(len(adj)):
        if u in seen:
            continue
        count += 1
        todo = [u]
        seen.add(u)
        while todo:
            for v in adj[todo.pop()]:
                if v not in seen:
                    seen.add(v)
                    todo.append(v)
    return count


def period_rank(cycles):
    nonzero = [(x, y) for x, y in cycles if x or y]
    if not nonzero:
        return 0
    x, y = nonzero[0]
    return 1 + any((x*b-y*a) % 5 for a, b in nonzero)


def check_physical_rank(marked):
    physical = [set() for _ in range(22)]
    target = [[] for _ in range(11)]
    for k in range(33):
        step = k // 11 + 1
        i = k % 11
        j = (i + step) % 11
        if k in marked:
            gain = (step, int(step > 1))
            target[i].append((j, gain))
            target[j].append((i, tuple(-v for v in gain)))
        else:
            u, v = ((i, 11+(i-2)%11), ((i-1)%11, 11+i), (i, 11+i))[step-1]
            physical[u].add(v)
            physical[v].add(u)

    potential = {}
    cycles = []
    parts = 0
    for root in range(11):
        if root in potential:
            continue
        parts += 1
        potential[root] = (0, 0)
        todo = [root]
        while todo:
            u = todo.pop()
            for v, (x, y) in target[u]:
                a, b = potential[u]
                new = ((a+x) % 5, (b+y) % 5)
                if v not in potential:
                    potential[v] = new
                    todo.append(v)
                else:
                    a, b = potential[v]
                    cycles.append(((new[0]-a) % 5, (new[1]-b) % 5))
    rank = period_rank(cycles)
    beta = len(marked) - 11 + parts
    pieces = components(physical)
    assert rank == beta - pieces + 1
    return rank, pieces


def check_sampled_sets():
    all_edges = set(range(33))
    chosen = {frozenset(all_edges), frozenset()}
    for i in range(34):
        chosen.add(frozenset(range(i)))
    for size in [1, 2, 3]:
        for edges in combinations(range(33), size):
            chosen.add(frozenset(edges))
            chosen.add(frozenset(all_edges.difference(edges)))
    selected = [i for i in range(11)]
    for mask in range(1 << len(selected)):
        chosen.add(frozenset(e for j, e in enumerate(selected) if mask >> j & 1))
    ranks = Counter(check_physical_rank(s)[0] for s in chosen)
    assert set(ranks) == {0, 1, 2}
    print(f"{len(chosen)} labeled torus restrictions satisfy the physical rank identity")


def check_clique():
    # Delete 0 from the K7 triangular torus. Increments on steps 1,2,3
    # are a, 2a+d, 3a+d. The retained cycles 1-2-3-1 and
    # 1-2-3-4-5-6-1 have periods -d and 7a+d, respectively.
    edges = [(i, (i+s)%7, s) for i in range(1, 7) for s in (1, 2, 3) if (i+s)%7]
    assert len(edges) == len({frozenset((i, j)) for i, j, _ in edges}) == 15
    good = set()
    for a, d in product(range(5), repeat=2):
        for colors in product(range(5), repeat=5):
            c = (None, 0) + colors
            if all((c[j]-c[i]-s*a-(s>1)*d) % 5 for i, j, s in edges):
                good.add((a, d))
                break
    assert good == set(product(range(5), repeat=2)) - {(0, 0)}
    print("Exactly 24 of 25 surface classes on the six-clique are colorable")


if __name__ == "__main__":
    check_sampled_sets()
    check_clique()
