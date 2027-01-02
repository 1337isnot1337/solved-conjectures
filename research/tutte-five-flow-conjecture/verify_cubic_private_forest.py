"""Check the sharp rank-three spanning-tree example on the Petersen graph."""

from itertools import product


# Outer cycle, spokes, inner pentagram, with endpoints in reference orientation.
EDGES = ([(i, (i + 1) % 5) for i in range(5)]
         + [(i, 5 + i) for i in range(5)]
         + [(5 + i, 5 + (i + 2) % 5) for i in range(5)])
INCIDENCES = [
    [(e, 1 if tail == v else -1) for e, (tail, head) in enumerate(EDGES)
     if v in (tail, head)] for v in range(10)
]
CHORDS = (4, 10, 11, 12, 13, 14)
GENERATORS = ((1, 3, 2, 4, 4, 1), (1, 1, 2, 2, 2, 3), (0, 1, 1, 4, 3, 3))
WITNESSES = {
    0: (1, 3, 1), 1: (1, 0, 1), 2: (1, 0, 0), 4: (0, 0, 1), 5: (1, 3, 3),
    8: (0, 1, 0), 10: (1, 2, 0), 12: (1, 2, 3), 14: (1, 1, 2),
}


def lift(chord_values):
    """Conservation determines the tree currents by eliminating leaves."""
    currents = [None] * len(EDGES)
    for edge, value in zip(CHORDS, chord_values):
        currents[edge] = value
    for vertex in (5, 6, 7, 8, 9, 4, 3, 2, 1):
        incidences = INCIDENCES[vertex]
        (missing, sign), = [(edge, s) for edge, s in incidences if currents[edge] is None]
        known_sum = sum(s * currents[edge] for edge, s in incidences if edge != missing)
        currents[missing] = (-sign * known_sum) % 5
    return currents


def check():
    private_edges = set()
    verified_witnesses = set()
    distinct = set()
    for coefficients in product(range(5), repeat=3):
        chords = tuple(sum(c * v for c, v in zip(coefficients, column)) % 5
                       for column in zip(*GENERATORS))
        distinct.add(chords)
        currents = lift(chords)
        defects = set()
        for vertex, incidences in enumerate(INCIDENCES):
            a, b, c = [sign * currents[edge] % 5 for edge, sign in incidences]
            assert (a + b + c) % 5 == 0
            if (a - b) * (b - c) * (c - a) % 5:
                defects.add(vertex)
        zeros = [e for e, value in enumerate(currents) if value == 0]
        assert bool(defects) == (0 < len(zeros) < len(EDGES))
        assert (len(defects) == 2) == (len(zeros) == 1)
        if len(zeros) == 1:
            e, = zeros
            assert defects == set(EDGES[e])
            private_edges.add(e)
            if WITNESSES.get(e) == coefficients:
                verified_witnesses.add(e)

    assert len(distinct) == 5 ** 3
    assert private_edges == verified_witnesses == set(WITNESSES)
    components = [{v} for v in range(10)]
    for edge in sorted(private_edges):
        u, v = EDGES[edge]
        left = next(part for part in components if u in part)
        right = next(part for part in components if v in part)
        assert left is not right
        components.remove(right)
        left.update(right)
    assert len(components) == 1
    print('125 distinct circulations, 9 private edges forming a spanning tree on 10 vertices.')


if __name__ == '__main__':
    check()
