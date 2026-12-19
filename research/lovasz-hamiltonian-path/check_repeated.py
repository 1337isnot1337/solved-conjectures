"""Construct the cycle in repeated-layers.md over the Petersen graph. Run with Python 3."""
from collections import defaultdict
from itertools import product


def require(condition):
    if not condition:
        raise ValueError("cycle check failed")


# Outer rim, inner star, and spokes. Double the spokes for two visits.
spokes = [(i, i + 5) for i in range(5)]
edges = ([(i, (i + 1) % 5) for i in range(5)] +
         [(i + 5, (i + 2) % 5 + 5) for i in range(5)] + spokes)
adj = [sorted(b if a == v else a for a, b in edges if v in (a, b))
       for v in range(10)]
require(all(len(row) == 3 for row in adj))
walk, stack, unused = [], [0], edges + spokes
while stack:
    v = stack[-1]
    for e in unused:
        if v in e:
            unused.remove(e)
            stack.append(e[1] if e[0] == v else e[0])
            break
    else:
        walk.append(stack.pop())
require(not unused and walk.pop() == walk[0])
require(all(walk.count(v) == 2 for v in range(10)))
words = list(product(range(2), repeat=3))
points = {(v, w) for v in range(10) for w in words}


def label(point, neighbor):
    v, w = point
    return w[adj[v].index(neighbor)]


# Each slot accepts a full class with prescribed incoming and outgoing labels.
slots = []
for i, v in enumerate(walk):
    groups = defaultdict(list)
    for w in words:
        x = v, w
        groups[label(x, walk[i-1]), label(x, walk[(i+1) % len(walk)])].append(x)
    for group in groups.values():
        require(len(group) % 2 == 0)
        slots.extend([(i, group)] * (len(group) // 2))

owner = {}


def augment(slot, seen):
    for x in slots[slot][1]:
        if x in seen:
            continue
        seen.add(x)
        if x not in owner or augment(owner[x], seen):
            owner[x] = slot
            return True
    return False


for j in range(len(slots)):
    require(augment(j, set()))
require(set(owner) == points)
layers = [[] for _ in walk]
for x, j in owner.items():
    layers[slots[j][0]].append(x)

succ, parts = {}, []
for i, v in enumerate(walk):
    j = (i + 1) % len(walk)
    for bit in (0, 1):
        left = sorted(x for x in layers[i] if label(x, walk[j]) == bit)
        right = sorted(y for y in layers[j] if label(y, v) == bit)
        require(len(left) == len(right) == 2)
        succ.update(zip(left, right))
        parts.append(left)
require(set(succ) == set(succ.values()) == points)


def circuit():
    start = min(points)
    seq = [start]
    while succ[seq[-1]] != start:
        require(len(seq) < len(points))
        seq.append(succ[seq[-1]])
    return seq


seq = circuit()
joins = 0
while len(seq) < len(points):
    for a, b in parts:
        if (a in seq) != (b in seq):
            succ[a], succ[b] = succ[b], succ[a]
            old = len(seq)
            seq = circuit()
            require(len(seq) > old)
            joins += 1
            break
    else:
        raise ValueError("cannot join the chosen cycle")

require(len(seq) == 80 and set(seq) == points)
for (u, a), (v, b) in zip(seq, seq[1:] + seq[:1]):
    require((u, v) in edges or (v, u) in edges)
    require(a[adj[u].index(v)] == b[adj[v].index(u)])
print(f"{len(walk)} layers, {joins} joins, {len(seq)} distinct vertices, all edges verified")
