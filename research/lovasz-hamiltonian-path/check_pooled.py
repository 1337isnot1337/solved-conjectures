"""Construct and verify two Hamilton cycles over the Petersen graph."""
from collections import Counter, defaultdict
from itertools import product


def check(test):
    if not test:
        raise ValueError("cycle check failed")


def euler(arcs):
    out = defaultdict(list)
    for a, b in arcs:
        out[a].append(b)
    stack, order = [arcs[0][0]], []
    while stack:
        if out[stack[-1]]:
            stack.append(out[stack[-1]].pop())
        else:
            order.append(stack.pop())
    order.reverse()
    check(order[0] == order[-1] and Counter(zip(order, order[1:])) == Counter(arcs))
    return order[:-1]


# Outer and inner vertices are disjoint pairs on adjacent blocks.
outer = [tuple(sorted((i, (i + 1) % 5))) for i in range(5)]
outer = [outer[2*i % 5] for i in range(5)]
inner = [tuple(sorted(((2*i + 2) % 5, (2*i + 4) % 5))) for i in range(5)]
blocks = outer + inner
check(len(set(blocks)) == 10)
def match(left, right, allowed):
    mate = {}

    def augment(i, seen):
        for j, b in enumerate(right):
            if j in seen or not allowed(left[i], b):
                continue
            seen.add(j)
            if j not in mate or augment(mate[j], seen):
                mate[j] = i
                return True
        return False

    for i in range(len(left)):
        check(augment(i, set()))
    return [(left[mate[j]], b) for j, b in enumerate(right)]


def visits(p):
    if p == 5:
        path = outer + [inner[i] for i in (4, 1, 3, 0, 2)]
        arcs = list(zip(path, path[1:]))
        arcs += match(path + [path[-1]], path + [path[0]],
                      lambda a, b: not set(a) & set(b))
        cover = match(blocks, blocks, lambda a, b: (a, b) in arcs)
    else:
        cover = [(outer[i], outer[(i+1) % 5]) for i in range(5)]
        cover += [(inner[i], inner[(i+2) % 5]) for i in range(5)]
        arcs = cover + list(zip(outer, inner)) + list(zip(inner, outer))
    check(all(not set(a) & set(b) for a, b in arcs))
    first = euler(arcs)
    states = list(zip(first, first[1:] + first[:1]))
    next_block = dict(cover)
    tour = euler(2 * list(zip(states, states[1:] + states[:1])) +
                 (p-4) * [((a, b), (b, next_block[b])) for a, b in cover])
    walk = [a for a, b in tour]
    check(Counter(walk) == Counter({a: p for a in blocks}))
    turns = Counter(zip(walk[-1:] + walk[:-1], walk, walk[1:] + walk[:1]))
    check(all(turns[a, b, c] >= 2 for (a, b), (_, c) in zip(states, states[1:] + states[:1])))
    print(f"p={p}, {sum(n == 1 for n in turns.values())} singleton turns")
    return tour


def reduce_at(x, pair, p):
    # Canonical representative modulo the line spanned by e_i - e_j.
    y = list(x)
    i, j = pair
    y[j] = (y[j] + y[i]) % p
    y[i] = 0
    return tuple(y)


def label(a, x, p):
    # On the three positions outside a, the weights are pairwise distinct.
    return sum(i * x[i] for i in range(5) if i not in a) % p


def verify(p):
    tour = visits(p)
    points = set()
    for prefix in product(range(p), repeat=4):
        x = prefix + (-sum(prefix) % p,)
        for a in blocks:
            points.add((a, reduce_at(x, a, p)))
    check(len(points) == 10 * p**3)
    slices = defaultdict(list)
    for a, x in sorted(points):
        slices[a, label(a, x, p)].append((a, x))
    seen = Counter()
    layers = []
    for a, _ in tour:
        layers.append(slices[a, seen[a]])
        seen[a] += 1

    tails, heads = defaultdict(list), defaultdict(list)
    for i, (a, b) in enumerate(tour):
        for _, x in layers[i]:
            tails[a, b, reduce_at(x, b, p)].append((a, x))
        for _, y in layers[(i+1) % len(tour)]:
            heads[a, b, reduce_at(y, a, p)].append((b, y))
    check(tails.keys() == heads.keys())
    succ = {}
    for key, group in tails.items():
        check(len(group) == len(heads[key]) >= 2)
        succ.update(zip(group, heads[key]))
    check(set(succ) == set(succ.values()) == points)

    # Maintain components of the cycle cover under successor exchanges.
    parent = {x: x for x in points}


    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x


    for x, y in succ.items():
        parent[root(x)] = root(y)
    joins = 0
    for group in tails.values():
        x = group[0]
        for y in group[1:]:
            if root(x) != root(y):
                succ[x], succ[y] = succ[y], succ[x]
                parent[root(x)] = root(y)
                joins += 1

    start = v = min(points)
    visited = set()
    while v not in visited:
        visited.add(v)
        a, x = v
        b, y = succ[v]
        check(not set(a) & set(b))
        check(reduce_at(x, b, p) == reduce_at(y, a, p))
        v = succ[v]
    check(v == start and visited == points)
    print(f"{len(tour)} visits, {len(tails)} components, {joins} joins, {len(visited)} vertices")


for prime in (5, 7):
    verify(prime)
