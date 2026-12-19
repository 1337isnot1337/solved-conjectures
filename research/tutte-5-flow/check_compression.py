"""Check the fixed-direction compression obstruction with the Python standard library."""

from itertools import product

VERTICES = "ABCabc0123456789"
ARCS = "B0 A0 B1 C1 92 b2 9a 3c 3b 4a 4B A5 a5 6A 6c C7 c7 8C 8b 03 16 24 58 79".split()
OLD = tuple(map(int, "232323332141441144155555"))
FLIPPED = (2, -1, 2, -1, -2, 3, 1, -3, 4, -3, 4, 3, -2, 2, -1, 3, -4, 2, -1, 1, 1, 1, 1, -1)
HAMILTON = "A03b24B1C85a97c6"


def incidence(e, v):
    return (e[0] == v) - (e[1] == v)


def check_flow(values, k):
    assert len(values) == len(ARCS)
    assert all(0 < abs(f) < k for f in values)
    for v in VERTICES:
        assert sum(incidence(e, v) * f for e, f in zip(ARCS, values)) == 0


def modular_count():
    # A spanning tree of the edges off the prescribed matching.
    prescribed = {e: 1 for e, f in zip(ARCS, OLD) if f == 5}
    free = set(ARCS) - prescribed.keys()
    seen = {VERTICES[0]}
    tree = []
    while len(seen) < len(VERTICES):
        edge = next(e for e in sorted(free) if len(seen.intersection(e)) == 1)
        child, = set(edge) - seen
        tree.append((edge, child))
        seen.add(child)
        free.remove(edge)
    assert len(free) == 4
    count = 0
    for values in product(range(1, 5), repeat=len(free)):
        assignment = prescribed | dict(zip(sorted(free), values))
        for edge, child in reversed(tree):
            subtotal = sum(incidence(e, child) * f for e, f in assignment.items())
            value = (-incidence(edge, child) * subtotal) % 5
            if not value:
                break
            assignment[edge] = value
        else:
            assert all(sum(incidence(e, v) * f for e, f in assignment.items()) % 5 == 0
                       for v in VERTICES)
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O to run the checks.")
    edges = set(map(frozenset, ARCS))
    assert len(edges) == len(ARCS) == 24
    assert all(len(set(e)) == 2 and set(e) <= set(VERTICES) for e in ARCS)
    assert all(sum(v in e for e in ARCS) == 3 for v in VERTICES)
    assert sorted(HAMILTON) == sorted(VERTICES)
    assert all(frozenset((a, b)) in edges
               for a, b in zip(HAMILTON, HAMILTON[1:] + HAMILTON[0]))
    check_flow(OLD, 6)
    check_flow(FLIPPED, 5)
    assert OLD[-5:] == (5,) * 5 and max(OLD[:-5]) == 4
    assert FLIPPED[-5:] == (1, 1, 1, 1, -1)
    assert modular_count() == 0
    print("Hamiltonian cubic graph, 6-flow and one-reversal 5-flow checked.")
    print("256 assignments tested, zero modular extensions with all five units fixed.")
