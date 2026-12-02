gadgets = 0
for d in range(2, 25):
    for h in range(1, d + 1):
        n = d + 1
        port = n
        edges = {(i, j) for i in range(n) for j in range(n) if i != j}
        for i in range(h):
            j = (i + 1) % n
            edges.remove((i, j))
            edges.add((i, port))
            edges.add((port, j))
        assert all(
            sum(a == v for a, b in edges) == sum(b == v for a, b in edges) == d
            for v in range(n)
        )
        assert sum(a == port for a, b in edges) == sum(b == port for a, b in edges) == h
        gadgets += 1
d = 2
originals = {0, 1, 2, 3}
edges = {(0, 1), (1, 0), (2, 3), (3, 2), (1, 2), (2, 1)}
for port, base in [(0, 4), (3, 7)]:
    vertices = range(base, base + 3)
    edges.update((i, j) for i in vertices for j in vertices if i != j)
    edges.remove((base, base + 1))
    edges.update([(base, port), (port, base + 1)])
# Enumerate only by supported arcs.
cycles = set()


def visit(path):
    for e, f in edges:
        if e != path[-1]:
            continue
        if f == path[0] and len(path) >= 2:
            cycles.add(tuple(path))
        elif f > path[0] and f not in path:
            visit(path + [f])


for i in range(10):
    visit([i])
assert all(set(c) <= originals or len(set(c) & originals) <= 1 for c in cycles)
assert all(
    sum(a == v for a, b in edges) == sum(b == v for a, b in edges) == d
    for v in range(10)
)
print(
    f"{gadgets} gadget sizes and deficits, {len(cycles)} cycles in the complete two-port fixture"
)
